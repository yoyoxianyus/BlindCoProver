"""Two stateless text transports. No model-generated shell commands."""

import fcntl
import json
import os
import subprocess
import tempfile
import time
import uuid
from pathlib import Path
from urllib.request import HTTPRedirectHandler, Request, build_opener

from .tasks import ROOT

FLASH = "deepseek-flash"
ASTRA = "gpt-6.3-astra"
LOCAL = ROOT / ".local"
LEDGER = LOCAL / "calls.jsonl"
# Reserve at peak rates treating all input as uncached. This is the authorized cumulative limit.
CAP = 500.0
API_CEILING = 393216


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, *a):
        return None


def request(path, payload=None, timeout=600):
    key = os.getenv("DEEPSEEK_API_KEY")
    if not key:
        key = next(
            s.partition("=")[2].strip()
            for s in (Path.home() / ".config/crypto-research-agent/.env")
            .read_text()
            .splitlines()
            if s.startswith("DEEPSEEK_API_KEY=")
        )
    r = Request(
        "https://api.deepseek.com/" + path,
        headers={"Authorization": "Bearer " + key, "Content-Type": "application/json"},
        data=None if payload is None else json.dumps(payload).encode(),
    )
    with build_opener(NoRedirect()).open(r, timeout=timeout) as f:
        return json.load(f)


def balance():
    return float(
        next(
            b["total_balance"]
            for b in request("user/balance")["balance_infos"]
            if b["currency"] == "CNY"
        )
    )


def account(token, amount, **info):
    LOCAL.mkdir(exist_ok=True)
    with LEDGER.open("a+") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        f.seek(0)
        amounts = {row["id"]: row["cny_upper"] for row in map(json.loads, f)}
        if token not in amounts and sum(amounts.values()) + amount > CAP:
            raise RuntimeError("stop: project budget reached")
        f.write(
            json.dumps(dict(id=token, at=time.time(), cny_upper=amount, **info)) + "\n"
        )
        f.flush()
        os.fsync(f.fileno())


def deepseek(prompt, label, limit=API_CEILING, model=FLASH, *, high=True):
    pin, pout = {FLASH: (2, 8), "deepseek-v4-pro": (9, 27)}[model]
    if not high:
        raise ValueError("DeepSeek generation requires high reasoning")
    token = uuid.uuid4().hex
    reserve = ((len(prompt.encode()) + 1024) * pin + limit * pout) / 1e6
    account(token, reserve, label=label, state="reserved")
    data = request(
        "chat/completions",
        {
            "model": model,
            "messages": [{"role": "user", "content": prompt}],
            "thinking": {"type": "enabled"},
            "reasoning_effort": "high",
            "max_tokens": limit,
            "stream": False,
        },
    )
    u = data["usage"]
    charge = (u["prompt_tokens"] * pin + u["completion_tokens"] * pout) / 1e6
    account(token, charge, label=label, state="complete", usage=u, model=data["model"])
    c = data["choices"][0]
    return c["message"].get("content") or "", {
        "model": data["model"],
        "usage": u,
        "finish": c["finish_reason"],
        "reasoning_effort": "high",
        "thinking": "enabled",
        "max_tokens": limit,
        "cny_upper": charge,
    }


def codex(prompt, label, model=ASTRA, *, timeout=145):
    with tempfile.TemporaryDirectory() as d:
        p = subprocess.run(
            [
                "codex",
                "exec",
                "--ephemeral",
                "--ignore-user-config",
                "--skip-git-repo-check",
                "-s",
                "read-only",
                "--json",
                "-m",
                model,
                "-c",
                'model_reasoning_effort="high"',
                "-",
            ],
            input=prompt,
            text=True,
            capture_output=True,
            check=False,
            cwd=d,
            timeout=timeout,
            env={
                k: v
                for k, v in os.environ.items()
                if k in {"PATH", "HOME", "LANG", "TMPDIR", "USER", "CODEX_HOME"}
            },
        )
    events = [json.loads(s) for s in p.stdout.splitlines() if s.startswith("{")]
    if p.returncode or not events or events[-1]["type"] != "turn.completed":
        raise RuntimeError(
            "Codex failed: "
            + str(
                [e.get("message", "")[:160] for e in events if e["type"] == "error"][
                    -1:
                ]
            )
        )
    items = [e["item"] for e in events if e["type"] == "item.completed"]
    if any(i["type"] not in ("agent_message", "reasoning") for i in items):
        raise RuntimeError("unexpected tool use: discard run")
    return [i["text"] for i in items if i["type"] == "agent_message"][-1], {
        "model": model,
        "usage": events[-1]["usage"],
    }
