#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh RayColor RayAllocate RayTuple RayAmplify RaySpacing RayBalance RayResidue RayMultiply RayJoin RayShape RayProportion AuditRay
./replay.sh AuditRay $(cat ray.roots)
