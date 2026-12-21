#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
./check_spin.sh
for test in check_a5 check_s5 check_spin check_quintics; do
  python3 -I "$test.py"
done
