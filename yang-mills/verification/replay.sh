#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
out=$(CDPATH= cd -- "${1:?Pass the clean build directory printed by check.sh}" && pwd)
export ELAN_TOOLCHAIN="$(cat "$here/../lean-toolchain")"
mathlib_path=$(cd "$here/.." && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$mathlib_path"
cd "$out"
set --
for file in *.lean; do
  if test "$file" = Audit.lean; then continue; fi
  name=${file%.lean}
  test -f "$name.olean"
  set -- "$@" "$name"
done
exec lean -j 2 --run "$here/verification/Replay.lean" "$@"
