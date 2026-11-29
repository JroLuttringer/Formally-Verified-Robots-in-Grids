#!/usr/bin/env bash
set -euo pipefail

proof_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
pactole_pin=aa062c4d85ca7d814a8c80db33f447f096bdf7ec
pactole_dir="${PACTOLE:-$HOME/coqwork/coq-pactole}"

if [[ ! -d "$pactole_dir" ]]; then
  printf 'Set PACTOLE to a checkout of coq-pactole at %s.\n' "$pactole_pin" >&2
  exit 1
fi
pactole_dir="$(cd "$pactole_dir" && pwd)"
if [[ "$(git -C "$pactole_dir" rev-parse HEAD)" != "$pactole_pin" ]]; then
  printf 'Pactole must be checked out at %s.\n' "$pactole_pin" >&2
  exit 1
fi

cd "$pactole_dir"
rocq makefile -f _CoqProject -o Makefile.coq
make -f Makefile.coq -j "${JOBS:-4}" Setting.vo Spaces/Grid.vo \
  Models/NoByzantine.vo CaseStudies/Exploration/Definitions.vo

cd "$proof_dir"
python3 gen_rules.py --check
rocq makefile -f _CoqProject -Q "$pactole_dir" Pactole -o Makefile.coq
make -f Makefile.coq -j "${JOBS:-4}"
