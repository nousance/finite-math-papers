#!/usr/bin/env bash
# Regenerate all tables before consulting either optional reference.
set -euo pipefail
if [[ $# -lt 1 || $# -gt 3 ]]; then
    echo "Usage: bash checks/dual.sh build-directory [lower-reference [next-directory]]" >&2
    exit 2
fi
mkdir -p "$1"
build=$(cd "$1" && pwd)
export TMPDIR="$build"
source_dir=$(cd "$(dirname "$0")" && pwd)
threads=${DUAL_THREADS:-3}
flags=(-std=c++20 -O3 -pthread -Wall -Wextra -Werror "-DDUAL_THREADS=$threads")
if [[ ${DUAL_NATIVE:-1} == 1 ]]; then flags+=(-march=native); fi
if [[ ${DUAL_ALTERNATE:-0} == 1 ]]; then flags+=(-DDUAL_ALTERNATE); fi
for r in 2 3 4 5 6 7; do
    "${CXX:-c++}" "${flags[@]}" "-DRANK=$r" "$source_dir/dual_test.cpp" -o "$build/test$r"
    "$build/test$r" 2>"$build/test-log$r"
    "${CXX:-c++}" "${flags[@]}" "-DRANK=$r" "$source_dir/dual_grow.cpp" -o "$build/count$r"
    "$build/count$r" > "$build/profiles$r" 2>"$build/log$r"
done
cat "$build/log7"
python3 -IBS -Werror "$source_dir/dual_counts.py" "$build"
if [[ $# -ge 2 ]]; then
    cmp "$build/lower.txt" "$2"
    echo "All lower-rank coefficients agree"
fi
if [[ $# -ge 3 ]]; then
    cmp "$build/dual6.txt" "$3/next_coefficients.txt"
    cmp "$build/joint7.txt" "$3/next_joint.txt"
    cmp "$build/whitney6.txt" "$3/next_whitney.txt"
    cmp "$build/power6.txt" "$3/next_square.txt"
    cmp "$build/powers6.txt" "$3/next_powers.txt"
    echo "Ordered counts, capacities, Whitney numbers and both power tables agree"
fi
