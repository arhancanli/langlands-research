#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh SwanFactors SwanGauss SwanWeyl SwanBudget SwanLocal SwanDigits SwanLabels SwanDirichlet SwanEquation SwanRecovery AuditSwan
./replay.sh AuditSwan $(cat swan.roots)
