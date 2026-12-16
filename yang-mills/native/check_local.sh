#!/bin/sh
# Fast path for a trusted native build. Reuse only the upstream .oleans.
# This does not certify the supplied .oleans against their sources.
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
exec sh "$here/check.sh" --local "$@"
