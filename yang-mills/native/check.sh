#!/bin/sh
# Run after ../check.sh. The second argument is the November release's lean directory.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
mode=full
if test "${1:-}" = --local; then
  mode=local
  shift
fi
if test "$#" != 2; then
  echo "Usage: sh check.sh BASE_BUILD PINNED_LEAN" >&2
  echo "       sh check_local.sh BASE_BUILD PREBUILT_NATIVE" >&2
  exit 2
fi
base=$(CDPATH= cd -- "$1" && pwd)
source=$(CDPATH= cd -- "$2" && pwd)
if test -n "${NATIVE_MATHLIB_PATH:-}"; then
  # For a separately prepared Lean 4.33.1 / Mathlib environment.
  mathlib_path=$NATIVE_MATHLIB_PATH
else
  export ELAN_TOOLCHAIN="$(cat "$here/../../lean-toolchain")"
  mathlib_path=$(cd "$here/../.." && lake env printenv LEAN_PATH)
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/ym-native.XXXXXX")
cd "$out"
out=$PWD
printf 'Native build in %s\n' "$out"
export LEAN_PATH="$out:$base:$mathlib_path"
lean --version
python3 -I "$here/build_native.py" "$mode" "$base" "$source"
lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false AuditNative.lean > audit.log || {
  cat audit.log >&2
  exit 1
}
cat audit.log
lean -j 2 --run ReplayNative.lean > replay.log || {
  cat replay.log >&2
  exit 1
}
cat replay.log
if test "$mode" = full; then
  # Replay the ported imports separately, over Mathlib and the public interface.
  lean -j 2 --run "$here/ReplayUpstream.lean" "$here/original.sha256" \
    "$here/compiler-only.txt" > upstream-replay.log || {
    cat upstream-replay.log >&2
    exit 1
  }
  cat upstream-replay.log
fi
