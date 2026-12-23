"""Lock all tasks before calling models on held-out inputs."""

from concurrent.futures import ThreadPoolExecutor

from .checker import check, compile_ec
from .run import write
from .tasks import REV, ROOT, SPLITS, sha, tasks


def test(t):
    a = t.source.endswith(".eca")
    gold = check(t, t.reference)
    empty = compile_ec(t.render(""), a)
    print(
        t.name,
        gold["ok"],
        empty[0],
        gold["message"][-300:] if not gold["ok"] else "",
        flush=True,
    )
    return {
        "split": t.split,
        "name": t.name,
        "source": t.source,
        "hash": t.fingerprint,
        "gold": gold,
        "empty_accepted": empty[0],
        "empty_error": empty[1][-250:],
    }


def main():
    path = ROOT / "protocol.json"
    if path.exists():
        raise RuntimeError("already locked")
    ts = [t for sp in SPLITS for t in tasks(sp)]
    assert len({t.name for t in ts}) == len(ts)
    with ThreadPoolExecutor(3) as pool:
        rows = list(pool.map(test, ts))
    write(ROOT / "reports/preflight.json", rows)
    eligible = {
        r["name"]: r["hash"]
        for r in rows
        if r["gold"]["ok"] and not r["empty_accepted"]
    }
    if len(eligible) < 30:
        raise RuntimeError("fix toolchain first")
    write(
        path,
        {
            "rev": REV,
            "eligible": eligible,
            "rounds": 2,
            "alternatives": 3,
            "primary": "independent compile -no-eco of first accepted proof, per eligible test lemma",
            "A": "deepseek-flash nonthinking 3072 then low 24576",
            "B": "A + validated DeepSeek strategy",
            "C": "B + validated Astra review",
            "D": "codex exec gpt-6.3-astra high, tools prohibited, same textual checker feedback",
            "gate": "accept iff no validation regressions and more solved or same solved with fewer candidate slots to success. Failures count six.",
            "code": {
                f.name: sha(f.read_text()) for f in sorted((ROOT / "cra").glob("*.py"))
            },
        },
    )


if __name__ == "__main__":
    main()
