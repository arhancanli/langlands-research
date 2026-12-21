#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "${QV_MATHLIB_ENV:-$here}"
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_PATH="$here:$(cat "$here/.lean-path-local")"
export LEAN_SYSROOT="$(lean --print-prefix)"
cd "$here"
exec "$LEAN_SYSROOT/bin/lean" -j2 --run Replay.lean "$@"
