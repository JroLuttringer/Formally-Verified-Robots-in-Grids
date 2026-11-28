# Source from bash (Linux or WSL):  source coq/tools/env.sh
COQDIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# User-space toolchain (no sudo): micromamba env "coqenv" provides opam, gmp, m4, unzip;
# opam switch "default" provides Rocq/Coq.
E=$HOME/mamba/envs/coqenv
export PATH="$HOME/.local/bin:/usr/local/bin:/usr/bin:/bin:$E/bin"
export C_INCLUDE_PATH=$E/include
export LIBRARY_PATH=$E/lib
export LD_LIBRARY_PATH=$E/lib
export PKG_CONFIG_PATH=$E/lib/pkgconfig
export OPAMROOT=$HOME/.opam
export OPAMYES=1
if [ -d "$OPAMROOT/default" ]; then eval "$(opam env --switch=default --set-switch 2>/dev/null)"; fi
