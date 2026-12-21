#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh GridTensor GridScale GridLimit PeriodDisc PeriodPropagation PeriodFilter PeriodAccelerate PeriodSample PeriodOrbit Dilation Continuation Sampling Rays Separation Discs Directional HeckeDefect RayTransfer AngularCriterion Lower LowerMellin Weyl MomentKernel MomentProject TransferBeta TransferRound TransferFourier TransferRows TransferLocal TransferFinite AuditTransfer
./replay.sh AuditTransfer $(cat transfer.roots)
