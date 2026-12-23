"""Longer wall-time sensitivity for interrupted, fully public GPT references."""

import argparse
import time
from concurrent.futures import ThreadPoolExecutor

from .live import LOG, attempt, build, feedback, freeze, read


def trajectory(k, prefix):
    rows = []
    for j in (1, 2):
        path = LOG / k / f"{prefix}{j}.json"
        if not path.exists():
            return []
        r = read(path)
        if "checks" not in r:
            return []
        rows.append(r)
        if r["rank"]:
            break
    return rows


def interrupted(rows):
    return any("TimeoutExpired" in x["transport"] for x in rows)


def run():
    data = freeze()
    todo = [k for k, t in data.items() if t.split in ("test", "holdout")]

    def one(k):
        t = data[k]
        r = attempt(t, k, "extended1", build(t), True)
        if not r["rank"]:
            attempt(t, k, "extended2", build(t, feedback=feedback(r)), True)

    futures = []
    with ThreadPoolExecutor(3) as ex:
        while todo:
            pending = []
            for k in todo:
                rows = trajectory(k, "ref")
                if not rows:
                    pending.append(k)
                elif interrupted(rows):
                    futures.append(ex.submit(one, k))
            todo = pending
            if todo:
                time.sleep(4)
        for f in futures:
            f.result()


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--subscription", action="store_true", required=True)
    p.parse_args()
    run()
