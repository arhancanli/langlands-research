#!/bin/sh
# Small incremental development builds using the same Lake environment as check.sh.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
if [ ! -s "$here/.lean-path-local" ]; then lake env printenv LEAN_PATH > "$here/.lean-path-local"; fi
export LEAN_PATH="$here:$(cat "$here/.lean-path-local")"
export LEAN_SYSROOT="$(lean --print-prefix)"
cd "$here"
for module in "$@"; do
  "$LEAN_SYSROOT/bin/lean" -j2 -o "$module.olean" "$module.lean" > "$module.log" 2>&1 || { cat "$module.log"; exit 1; }
  cat "$module.log"
done
