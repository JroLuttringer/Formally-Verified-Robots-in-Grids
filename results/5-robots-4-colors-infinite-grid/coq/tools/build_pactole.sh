#!/bin/bash
# Build the Pactole port (after tools/build.sh and tools/install_pactole.sh).
set -e
source "$(dirname "${BASH_SOURCE[0]}")/env.sh"
P=${PACTOLE:-$HOME/coqwork/coq-pactole}
cd $COQDIR/pactole
for f in PactoleModel.v PactoleBridge.v PactoleMain.v PactoleAssumptions.v; do
  echo "ROCQ compile pactole/$f"
  rocq compile -Q "$P" Pactole -R $COQDIR Robots \
    -w -notation-overridden -w -deprecated-syntactic-definition-since-8.20 -w -deprecated-from-Coq "$f" 2>&1 \
    | grep -v "^Warning\|deprecated\|compatibility with older\|^File .*characters\|^\s*\[" || true
  test -f "${f%.v}.vo"
done
