#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh CoprimeProduct CoprimeSpan CoprimeRows CoprimeCycle CoprimeCocycle CoprimeBlocks CoprimeLines CoprimeCut CoprimeMinimum CoprimeContact CoprimeBoundary CoprimeExact CoprimeErase CoprimeBalanced CoprimeMultiplicity CoprimeInertia AuditCoprime
./replay.sh AuditCoprime $(cat coprime.roots)
