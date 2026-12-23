"""Offline substitution stress test. No model calls, no real diagnostic differences."""

from collections import Counter

from .checker import compile_ec
from .live import OUT, freeze, sha, write
from .live_cover import QUESTION
from .live_privacy import dictionary, summarize
from .live_query import payload
from .tasks import ROOT


def stress(ts):
    probe = {"candidates": ["trivial."], "checks": [{"message": "incomplete proof"}]}
    data = {}
    for arm in ["fixed", "L", "S"]:
        messages = {
            k: QUESTION if arm == "fixed" else payload(t, probe, arm)[0]
            for k, t in ts.items()
        }
        stat = summarize(ts, messages)
        stat["candidate_set_histogram"] = dict(
            Counter(len(dictionary(msg, ts)) for msg in messages.values())
        )
        stat["message_sha256"] = {k: sha(msg) for k, msg in messages.items()}
        data[arm] = stat
    return data


def main():
    records = freeze()
    data = {
        s: stress({k: t for k, t in records.items() if t.split == s})
        for s in ["test", "holdout"]
    }
    src = (ROOT / "examples/FixedConsultation.ec").read_text()
    trials = [compile_ec(src, replay=True)[0] for _ in range(3)]
    # The same proof must fail if a query can depend on the private task.
    bad = src.replace("op request : int", "op request : task -> int").replace(
        "request slots hist", "request target slots hist"
    )
    ok, fail = compile_ec(bad, replay=True)
    assert not ok and all(trials)
    data["certificate"] = {
        "sha256": sha(src),
        "accepted": trials,
        "modified_control": ok,
        "failure": fail[-360:],
    }
    write(OUT / "stress.json", data)
    print(data["certificate"])


if __name__ == "__main__":
    main()
