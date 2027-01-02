#!/usr/bin/env bash
# Recompute the tables. Each stage writes to its own disposable build tree.
set -euo pipefail
if [[ $# -ne 1 ]]; then
    echo 'Usage: bash replay.sh path-for-new-build-directory' >&2
    exit 2
fi
mkdir -- "$1"
build=$(cd "$1" && pwd)
cd "$(dirname "$0")"
export TMPDIR="$build"

echo 'Growing closed point sets and ordering the pivots'
bash checks/next.sh "$build/growth" inputs/upstream/coefficients.txt
python3 -IBS -Werror checks/whitney_general.py "$build/growth"

echo 'Marking arbitrary bases, inverting flats and extending columns'
bash checks/dual.sh "$build/basis" inputs/upstream/coefficients.txt checks

echo 'Comparing marked profiles and the Whitney coefficients'
"${CXX:-c++}" -std=c++20 -Wall -Wextra -Werror -O3 checks/grig_pointed.cpp -o "$build/pointed"
"$build/pointed" >"$build/pointed.txt"
cmp checks/pointed.txt "$build/pointed.txt"
python3 -IBS -Werror checks/whitney.py inputs/upstream/coefficients.txt "$build/pointed.txt" "$build/basis/dual6.txt"

echo 'Whitney coefficients near half the leading base'
for program in whitney_review half_audit; do
    python3 -IBS -Werror "checks/$program.py" | tee "$build/$program.txt"
    cmp "$build/$program.txt" "checks/$program.txt"
done

echo 'Testing information retained by square and shifted counts'
python3 -IBS -Werror checks/projections.py

echo 'Counts by the number of observed and available types in large domains'
python3 -IBS -Werror checks/capacity.py "$build/growth" | tee "$build/capacity.txt"
python3 -IBS -Werror checks/capacity_direct.py "$build/growth" | tee "$build/capacity_direct.txt"
cmp reports/capacity.txt "$build/capacity.txt"
cmp reports/capacity_direct.txt "$build/capacity_direct.txt"

echo 'Independent support enumeration and the two further densities'
python3 -IBS -Werror checks/large_verify.py "$build/observed" 2 3 4 5 6 7 8 9
python3 -IBS -Werror checks/large_formula.py "$build/observed" --growth "$build/growth" | tee "$build/large_formula.txt"
sed '/^One-variable identity matches the parallel formula/d' reports/large_formula.txt > "$build/large_expected.txt"
cmp "$build/large_expected.txt" "$build/large_formula.txt"

echo 'Conditional majority boundaries in ranks six and seven'
python3 -IBS -Werror checks/rounding.py inputs/upstream/coefficients.txt inputs/upstream/majority.txt
python3 -IBS -Werror checks/boundary.py
python3 -IBS -Werror checks/transition7.py
python3 -IBS -Werror checks/surjections.py
python3 -IBS -Werror checks/figure.py "$build/majorities.svg"
cmp "$build/majorities.svg" majorities.svg

echo 'Partitioning the ones and checking the high-capacity corner'
bash checks/basic.sh "$build/census"
bash checks/cover.sh "$build/coverage" "$build/census"
python3 -IBS -Werror checks/review_basic.py "$build/census/representatives.txt"
bash checks/dual_large.sh "$build/basis" "$build/census"
echo 'All local computations passed.'
