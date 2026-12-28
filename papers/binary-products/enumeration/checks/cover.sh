#!/usr/bin/env bash
# Independent support coverage followed by the map and rectangle replay.
# Supply a disposable build directory and an existing basic.sh output directory.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'Usage: bash checks/cover.sh disposable-build-directory census-directory' >&2
    exit 2
fi
mkdir -p "$1"
build=$(cd "$1" && pwd)
census=$(cd "$2" && pwd)
export TMPDIR="$build"
cd "$(dirname "$0")"
"${CXX:-c++}" -std=c++20 -O3 -Wall -Wextra -Werror cover.cpp -o "$build/cover"
"$build/cover" "$census/supports.txt"
python3 -IBS -Werror basic_probe.py "$census/supports.txt" "$census/maps.txt" \
    "$census/representatives.txt" "$census/rectangles.txt"
