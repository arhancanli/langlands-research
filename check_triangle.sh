#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
lake env printenv LEAN_PATH > "$here/.lean-path-local"
cd "$here"
./dev.sh TriangleCoins TriangleStrips TriangleLayout TriangleBoundary TriangleRun TriangleForced TriangleNecessary TrianglePair TriangleBox TriangleStack TriangleColumn TriangleFill TriangleClassification AuditTriangle
./replay.sh AuditTriangle $(cat triangle.roots)
