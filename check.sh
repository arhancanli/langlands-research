#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
lean --version
git -C .lake/packages/mathlib rev-parse HEAD
export LEAN_PATH="$here:$(lake env printenv LEAN_PATH)"
export LEAN_SYSROOT="$(lean --print-prefix)"
lean="$LEAN_SYSROOT/bin/lean"
cd "$here"
"$lean" -j2 -o Tree.olean Tree.lean
"$lean" -j2 -o Action.olean Action.lean
"$lean" -j2 --run Replay.lean Action QV.Tree.Geometry.product QV.Tree.Geometry.realizes \
  QV.Tree.Geometry.faithful QV.Tree.Geometry.generated QV.Dual.all_fixed \
  QV.Dual.parameters QV.Dual.separates QV.Tree.Geometry.satake_sphere \
  QV.Tree.Geometry.satake_generator \
  QV.Tree.Geometry.characterization QV.Tree.Geometry.all_characters QV.Tree.Geometry.same_character QV.Tree.Geometry.euler_polynomial
"$lean" -j2 -o Orders.olean Orders.lean
"$lean" -j2 --run Replay.lean Orders QV.Orders.Adjoint.excess QV.Orders.Adjoint.pole_iff \
  QV.Orders.Adjoint.forced QV.Orders.Adjoint.minimum QV.Orders.Adjoint.sharp \
  QV.Orders.Adjoint.filtered QV.Orders.Spin.forced QV.Orders.Spin.simple_obstruction \
  QV.Orders.Spin.no_six_obstruction
python3 -I check_tree.py
python3 -I check_a5.py
