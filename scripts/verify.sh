#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
[[ $(uname -s) == Linux ]] || { echo "Run on an x86_64 Linux host with Lean 4.36.0 and con-ron." >&2; exit 2; }
export PATH="$HOME/.elan/bin:$PATH"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
export VECLIB_MAXIMUM_THREADS=1 BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C TZ=UTC
export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
unset LEAN_PATH LEAN_SRC_PATH COMPARATOR_BWRAP
export TMPDIR="$PWD/.lake/tmp" XDG_CACHE_HOME="$PWD/.lake/cache"
mkdir -p "$TMPDIR" "$XDG_CACHE_HOME"
export JOBS=${VERIFY_JOBS:-4}
exec python3 -B scripts/verify.py "$@"
