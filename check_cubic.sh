#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh CubeBlock CubeParam CubeOrth CubeIdeal CubeGauss CubeNorm CubeParseval CubeField CubeImprimitive CubeCorr CubeResidue CubeScale CubeCard CubeEnergy CubeNil CubeTriple CubeStation CubePower CubeLinear CubeKernel CubeCritical CubeBound CubeIndex CubeLocal CubeCancellation AuditCubic
./replay.sh AuditCubic $(cat cubic.roots)
