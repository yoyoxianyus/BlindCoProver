"""Checker/query entry point used by tool-using GPT (Codex) workers inside a task workspace.

usage: python -m cra.v4check WORKSPACE check PROOF_FILE
       python -m cra.v4check WORKSPACE query 'print X. search Y.'
The workspace holds task.json (prefix, suffix, source, budgets). Every call is logged to calls.jsonl
in the workspace; budgets are enforced here so the worker has the same checks as the loop arms.
"""

import json
import sys
import time
from pathlib import Path

from .checker import check
from .tasks import Task


def main():
    ws, mode, arg = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
    meta = json.loads((ws / ".task.json").read_text())
    task = Task(**meta["task"])
    logf = ws / ".calls.jsonl"
    calls = [json.loads(s) for s in logf.read_text().splitlines()] if logf.exists() else []
    used = sum(c["mode"] == mode for c in calls)
    limit = meta["limits"][mode]
    if used >= limit:
        print(f"Budget exhausted: {limit} {mode} calls already used.")
        return
    if mode == "check":
        body = Path(ws / arg).read_text() if (ws / arg).exists() else arg
        r = check(task, body.strip())
        out = "ACCEPTED: proof complete." if r["ok"] else r["message"]
        rec = {"mode": mode, "body": body, "ok": r["ok"], "message": r["message"]}
    else:
        from .collab import query

        out = query(task, arg)
        rec = {"mode": mode, "body": arg, "message": out}
    rec["at"] = time.time()
    with logf.open("a") as f:
        f.write(json.dumps(rec) + "\n")
    print(f"[{mode} {used + 1}/{limit}]\n{out}")


if __name__ == "__main__":
    main()
