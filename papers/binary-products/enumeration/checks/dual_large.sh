#!/usr/bin/env bash
# Additional independent check for min(a,b) >= 14 using the BasicCensus data.
set -euo pipefail
if [[ $# -ne 2 ]]; then
    echo "Usage: bash checks/dual_large.sh dual-build-directory basic-census-directory" >&2
    exit 2
fi
build=$(cd "$1" && pwd)
census=$(cd "$2" && pwd)
src=$(cd "$(dirname "$0")" && pwd)
export TMPDIR="$build"
python3 -IBS -Werror "$src/basic_probe.py" "$census/supports.txt" "$census/maps.txt" \
    "$census/representatives.txt" "$census/rectangles.txt"
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -Werror "$src/dual_large.cpp" -o "$build/large"
"$build/large" "$census/supports.txt" "$census/maps.txt" > "$build/large.txt"
python3 -IBS -Werror "$src/dual_large.py" "$build/large.txt" "$build/joint7.txt"
