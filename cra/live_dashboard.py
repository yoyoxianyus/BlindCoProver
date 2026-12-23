"""Standalone, offline results explorer. No credentials, network or task text."""

import json

from .live import OUT, read


def main():
    data = read(OUT / "statistics.json")
    stable = read(OUT / "stability.json")["summary"]
    tpl = (OUT / "template.htm").read_text()
    payload = json.dumps(
        {"stats": data, "stability": stable}, ensure_ascii=False
    ).replace("<", "\\u003c")
    (OUT / "dashboard.html").write_text(tpl.replace("__RESULTS__", payload))


if __name__ == "__main__":
    main()
