#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh Sampling GridMove GridSign GridScale GridTensor GridLimit GridLine GridBox GridJet GridDyadic SparsePrime SparseBrun SparseWeight SparseNodes SparseLimit AuditSparse
./replay.sh AuditSparse $(cat sparse.roots)
