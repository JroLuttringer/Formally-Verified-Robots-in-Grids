#!/bin/bash
# One-time toolchain install inside WSL (no sudo needed: gmp etc. come from micromamba env "coqenv").
set -e
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
opam switch create default ocaml-base-compiler.4.14.2 || true
eval "$(opam env --switch=default --set-switch)"
opam repo add rocq-released https://rocq-prover.org/opam/released || true
opam install -j 12 --assume-depexts rocq-runtime.9.1.0 rocq-core.9.1.0 rocq-stdlib
rocq --version || coqc --version
