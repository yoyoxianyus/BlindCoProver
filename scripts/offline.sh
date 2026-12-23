#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
exec /usr/bin/env -i PATH="/usr/bin:/bin:/usr/sbin" HOME="$HOME" HF_HUB_OFFLINE=1 TOKENIZERS_PARALLELISM=false \
 /usr/bin/sandbox-exec -f scripts/noip.sb "$PWD/.work/mlxenv/bin/python" -m "$@"
