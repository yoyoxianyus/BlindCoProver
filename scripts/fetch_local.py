import concurrent.futures
import hashlib
import json
import subprocess
from pathlib import Path

base = "mlx-community/DeepSeek-R1-Distill-Qwen-7B-4bit"
rev = "21848dbf533d2518a1ef895104820d5ee51317ea"
r = json.loads(
    subprocess.check_output(
        [
            "curl",
            "-fsSL",
            f"https://huggingface.co/api/models/{base}/revision/{rev}?blobs=true",
        ]
    )
)


def fetch(f):
    n = f["rfilename"]
    if n not in (
        "config.json",
        "tokenizer.json",
        "tokenizer_config.json",
        "special_tokens_map.json",
        "model.safetensors",
        "model.safetensors.index.json",
    ):
        return
    dest = Path(".work/ds7") / n
    print(n, f.get("size"), f.get("lfs", {}).get("sha256"), flush=True)
    if not dest.exists() or dest.stat().st_size != f.get("size"):
        subprocess.run(
            [
                "curl",
                "-fSLs",
                "--retry",
                "2",
                "--connect-timeout",
                "20",
                f"https://huggingface.co/{base}/resolve/{rev}/{n}?download=true",
                "-o",
                str(dest),
            ],
            check=True,
        )
    assert dest.stat().st_size == f["size"]
    if "lfs" in f:
        with dest.open("rb") as fp:
            assert hashlib.file_digest(fp, "sha256").hexdigest() == f["lfs"]["sha256"]
    print("verified", n, flush=True)


with concurrent.futures.ThreadPoolExecutor(6) as ex:
    list(ex.map(fetch, r["siblings"]))
