#!/bin/bash
# Build the development:  bash tools/build.sh [target]
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
cd $COQDIR
rocq makefile -f _CoqProject -o Makefile.coq >/dev/null
make -f Makefile.coq -j8 "$@"
