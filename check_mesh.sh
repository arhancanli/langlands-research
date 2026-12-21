#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh OrbitFrame MeshUnit MeshAverage MeshPower MeshOrbit Sampling Rays Separation Discs Directional Dilation Continuation HeckeDefect RayTransfer Lower LowerMellin Weyl TransferLocal MeshDetect MeshClosure GridTensor GridScale GridLimit PeriodDisc EdgeDisc MeshBoundary AuditMesh
./replay.sh AuditMesh $(cat mesh.roots)
