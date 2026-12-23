from concurrent.futures import ThreadPoolExecutor

from cra.sealed import OUT, body, check, compile_ec, guard, make, write


def test(i):
    t = make(i, "control")
    flag = ["lflag", "mflag", "rflag"][i % 3]
    b = body("={fuel,hist}", f"if {flag}{{1}} = {flag}{{2}} then b else !b")
    correct = check(t, b, True)
    empty = compile_ec(t.render(""))[0]
    return {
        "i": i,
        "ok": correct["ok"],
        "empty": empty,
        "msg": correct["message"][-120:],
    }


def main():
    guard()
    with ThreadPoolExecutor(2) as x:
        rs = list(x.map(test, range(12)))
    write(OUT / "controls.json", rs)
    print(sum(r["ok"] for r in rs), sum(r["empty"] for r in rs))


if __name__ == "__main__":
    main()
