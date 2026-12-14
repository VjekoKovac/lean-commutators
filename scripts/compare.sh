#!/usr/bin/env bash
# Run the pinned Lean release's Comparator with its standard Linux sandbox.
# Use a clean checkout and install bubblewrap before running this script.
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake --version
bwrap --version
sha256sum Challenge.lean Solution.lean comparator.json lean-toolchain lake-manifest.json
lake comparator --config=comparator.json
