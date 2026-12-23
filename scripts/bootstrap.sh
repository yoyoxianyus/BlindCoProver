#!/usr/bin/env bash
# Run from a trusted checkout. No system-wide installs or model calls.
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
mkdir -p .work
rev=64e52ca2e4fcea046eb5f04c6c05ec42eea1cc7b
if [ ! -d .work/shannon/.git ]; then
  git init -q .work/shannon
  git -C .work/shannon fetch --depth 1 https://github.com/SkyShannonProver/shannon-prover.git "$rev"
  git -C .work/shannon checkout --detach "$rev"
fi
test "$(git -C .work/shannon rev-parse HEAD)" = "$rev"
git -C .work/shannon diff --exit-code HEAD -- easycrypt-src eval/examples
uv venv --allow-existing --python 3.12 .venv
uv pip install --python .venv/bin/python z3-solver==4.15.4.0
cd .work
if [ "$(uname -s)-$(uname -m)" = Darwin-arm64 ]; then
  if [ ! -x opam ]; then
    curl -fsSL https://github.com/ocaml/opam/releases/download/2.6.1/opam-2.6.1-arm64-macos -o opam
    chmod +x opam
  fi
  if [ ! -x bin/micromamba ]; then
    curl -fsSL https://micro.mamba.pm/api/micromamba/osx-arm64/latest | tar -xj bin/micromamba
  fi
  if [ ! -d native ]; then
    bin/micromamba create -y --no-rc -r "$PWD/mamba" -p "$PWD/native" -c conda-forge \
      autoconf automake pkg-config gmp mpfr pcre2 zlib xz cmake ninja
  fi
  ln -sf "$PWD/native/bin/pkg-config.bin" pkgconf
  if [ ! -x cvc5-macOS-arm64-static/bin/cvc5 ]; then
    curl -fsSL https://github.com/cvc5/cvc5/releases/download/cvc5-1.2.1/cvc5-macOS-arm64-static.zip -o cvc.zip
    unzip -qo cvc.zip
  fi
  export PATH="$PWD:$PWD/native/bin:$PWD/cvc5-macOS-arm64-static/bin:$PATH"
  # Use the macOS package definitions with project-local native libraries.
  export OPAMVAR_os_distribution=homebrew PKG_CONFIG_PATH="$PWD/native/lib/pkgconfig"
  export C_INCLUDE_PATH="$PWD/native/include" CPLUS_INCLUDE_PATH="$PWD/native/include"
  export LIBRARY_PATH="$PWD/native/lib" DYLD_LIBRARY_PATH="$PWD/native/lib"
  export CPPFLAGS="-I$PWD/native/include" LDFLAGS="-L$PWD/native/lib"
fi
export OPAMROOT="$PWD/opamroot" OPAMJOBS=6 OPAMYES=1 PATH="$root/.venv/bin:$PATH"
if [ ! -f "$OPAMROOT/config" ]; then
  opam init --bare -ny
  opam option --global depext=false
fi
if [ ! -d "$OPAMROOT/cra" ]; then
  opam switch create cra ocaml-base-compiler.4.14.2
fi
export OPAMSWITCH=cra
if [ ! -x "$OPAMROOT/cra/bin/easycrypt" ]; then
  opam install ./shannon/easycrypt-src/easycrypt.opam
fi
export PATH="$OPAMROOT/cra/bin:$PATH"
why3 config detect -C "$PWD/why3.conf"
cd "$root"
.venv/bin/python -m unittest discover -s tests
