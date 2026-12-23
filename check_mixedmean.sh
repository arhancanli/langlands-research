#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh WedgePattern WedgeWindow WedgeBridge WedgePrefix WedgeStop WedgeMiddle MixedHolder MixedFourth MixedBudget MixedLimit MixedTraces MixedFamily MixedBinary MixedExclusion MixedMonodromy MixedProgression MixedShort MixedRectangle AuditMixedmean
./replay.sh AuditMixedmean $(cat mixedmean.roots)
