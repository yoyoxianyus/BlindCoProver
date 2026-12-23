"""Independent stability audit. Never modify the scoring records."""

import argparse

from .checker import check
from .live import LOG, OUT, freeze, read, sha, write
from .live_play import stage
from .live_reference import interrupted, trajectory


def rerun(t, k, a, r):
    if not r["rank"]:
        return None
    b = r["candidates"][r["rank"] - 1]
    expected = sha(t.render(b))
    assert expected == r["replay"]["sha256"]
    path = OUT / "serial" / k / (a + ".json")
    if path.exists():
        result = read(path)
        assert result["sha"] == expected
        return result
    ret = check(t, b, True)
    result = {
        "sha": expected,
        "seconds": ret["seconds"],
        "original": r["passed"],
        "repeat": ret["ok"],
        "timeout": ret["message"] == "Checker timeout",
    }
    write(path, result)
    return result


def run(partial=False):
    records = freeze()
    summary = {}
    for k, t in records.items():
        d = LOG / k
        for a in [
            "first",
            "N",
            "L",
            "S",
            "broadcastA",
            "broadcastB",
            "ref1",
            "ref2",
            "extended1",
            "extended2",
        ]:
            path = d / (a + ".json")
            if path.exists() and "checks" in (r := read(path)):
                x = rerun(t, k, a, r)
                if x:
                    summary[k + "/" + a] = x
    if partial:
        return
    stats = read(OUT / "statistics.json")
    table = {}
    for group, data in stats.items():
        table[group] = {}
        for strategy in data["groups"]:
            main = repeat = stable = 0
            for k, row in data["matrix"].items():
                if strategy in ("Astra", "extended"):
                    prefix = (
                        "extended"
                        if strategy == "extended" and interrupted(trajectory(k, "ref"))
                        else "ref"
                    )
                    a = prefix + str(len(trajectory(k, prefix)))
                else:
                    action = row["actions"][strategy]
                    a = "first" if action == "-" else stage(action)
                x = summary.get(k + "/" + a)
                if x:
                    main += int(x["original"])
                    repeat += int(x["repeat"])
                    stable += int(x["original"] and x["repeat"])
            assert main == data["groups"][strategy]["passed"]
            table[group][strategy] = {
                "first_score": main,
                "serial": repeat,
                "both": stable,
            }
    write(
        OUT / "stability.json",
        {"summary": table, "checked": len(summary), "records": summary},
    )
    print(len(summary), sum(r["original"] != r["repeat"] for r in summary.values()))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--partial", action="store_true")
    run(p.parse_args().partial)
