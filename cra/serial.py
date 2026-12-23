"""Additional single-worker stability check, keep initial grading and concurrent results intact."""

import json

from .checker import check
from .evolve import first
from .followup import OUT, entries, tasks
from .run import write


def main():
    primary = json.loads((OUT / "audit.json").read_text())
    parallel = json.loads((OUT / "stability-parallel.json").read_text())
    ts = {t.name: t for t in tasks("test")}
    assert set(primary) == set(parallel)
    results = {}
    for k, v in primary.items():
        if not v["rank"]:
            continue
        _, a, n = k.split("/")
        t = ts[n]
        rank, b = first(entries("test", a, t))
        assert rank == v["rank"]
        r = check(t, b, True)
        assert r.get("sha256") == v["replay"].get("sha256")
        results[k] = {
            **parallel[k],
            "serial": r["ok"],
            "seconds": r.get("seconds"),
            "failure": r["message"][-280:],
        }
        if not r["ok"]:
            print(k, r["message"][-100:], flush=True)
        if len(results) % 10 == 0:
            print(len(results), flush=True)
    write(OUT / "serial.json", results)
    print("complete", len(results), sum(v["serial"] for v in results.values()))


if __name__ == "__main__":
    main()
