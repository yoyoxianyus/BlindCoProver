#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .work/ds7
uv venv --allow-existing --python 3.12 .work/mlxenv
uv pip install --python .work/mlxenv/bin/python mlx==0.32.5 mlx-lm==0.32.2 transformers==5.27.1 huggingface-hub==2.8.0
.work/mlxenv/bin/python scripts/fetch_local.py
