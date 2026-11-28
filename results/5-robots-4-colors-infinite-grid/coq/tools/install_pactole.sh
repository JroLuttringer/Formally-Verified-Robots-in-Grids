#!/bin/bash
# One-time: fetch and build coq-pactole (commit aa062c4) for the Pactole port.
set -e
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
P=${PACTOLE:-$HOME/coqwork/coq-pactole}
if [ ! -d "$P" ]; then
  git clone https://gitlab.liris.cnrs.fr/pactole/coq-pactole.git "$P"
fi
cd "$P"
git checkout aa062c4d85ca7d814a8c80db33f447f096bdf7ec
rocq makefile -f _CoqProject -o Makefile
make -j8 Pactole_all.vo CaseStudies/Exploration/Definitions.vo
