#!/usr/bin/env bash
# Build, emit and independently replay the exact rank-six certificates.
set -euo pipefail
if [[ $# != 1 ]]; then
    echo "Usage: bash basic.sh disposable-build-directory" >&2
    exit 2
fi
mkdir -p "$1"
build=$(cd "$1" && pwd)
export TMPDIR="$build"
cd "$(dirname "$0")"
flags=(-std=c++20 -O3 -Wall -Wextra -Werror)
"${CXX:-c++}" "${flags[@]}" basic.cpp -o "$build/census"
"${CXX:-c++}" "${flags[@]}" basic_group.cpp -o "$build/group"
"${CXX:-c++}" "${flags[@]}" basic_partition.cpp basic_search.cpp -o "$build/partitions"
"$build/census" > "$build/supports.txt"
head -n 1 "$build/supports.txt"
tail -n 1 "$build/supports.txt"
"$build/group" "$build/maps.txt" < "$build/supports.txt" > "$build/representatives.txt"
"$build/partitions" "$build/rectangles.txt" < "$build/representatives.txt"
python3 -IBS -Werror basic_probe.py "$build/supports.txt" "$build/maps.txt" \
    "$build/representatives.txt" "$build/rectangles.txt"
python3 -IBS -Werror basic_lower.py
