#!/usr/bin/env bash
# Request just the Mathlib imports of this project and their dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t roots < <(
  sed -nE 's/^(public )?import (Mathlib\.[[:alnum:]_.]+)$/\2/p' ./*.lean Commutators/*.lean |
    sort -u
)
if ((${#roots[@]} == 0)); then
  echo 'No Mathlib imports found.' >&2
  exit 1
fi
lake exe cache get "${roots[@]}"
