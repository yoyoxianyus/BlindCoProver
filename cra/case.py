"""Independent replay + finite sanity checks for adaptive two-share privacy."""

from collections import Counter
from itertools import product

from .checker import compile_ec
from .evolve import entries, first
from .run import write
from .tasks import ROOT, sha
from .transfer import target


def distribution(secret, k, reuse):
    # Bool instance: two views. On a leading 0 switch to the right
    # share; otherwise stop early. Pre-sample even unused coins.
    histograms = Counter()
    for coins in product((0, 1), repeat=k):
        hist = ()
        for i in range(k):
            if hist and hist[-1] == 1:
                break
            r = coins[0] if reuse else coins[i]
            hist += (r ^ (secret if hist else 0),)
        histograms[str(hist)] += 1
    return histograms


def distance(k, reuse):
    x, y = (distribution(s, k, reuse) for s in (0, 1))
    return sum(abs(x[h] - y[h]) for h in set(x) | set(y)) / (2 * (2**k))


def main():
    t = target()
    _, b = first(entries("demo", "transfer", t))
    raw = t.render(b)
    stable = (ROOT / "examples/AdaptiveShares.ec").read_text()
    assert stable.startswith(t.prefix.split("equiv mobile_privacy")[0])
    assert t.goal in stable
    results = {}
    for name, s, n in [
        ("bit_seed", (ROOT / "examples/AdaptiveView.ec").read_text(), 1),
        ("raw", raw, 3),
        ("stabilized", stable, 5),
    ]:
        checks = [compile_ec(s, replay=True) for _ in range(n)]
        results[name] = {
            "sha256": sha(s),
            "replays": [ok for ok, _ in checks],
            "errors": [m[-240:] for ok, m in checks if not ok],
        }
        print(name, results[name]["replays"], flush=True)
    results["toy"] = {
        k: {"fresh_tv": distance(k, False), "reuse_tv": distance(k, True)}
        for k in range(1, 11)
    }
    write(ROOT / "reports/case.json", results)
    if not all(results["stabilized"]["replays"]):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
