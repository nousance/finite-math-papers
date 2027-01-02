#!/usr/bin/env bash
# The optional second argument is the rank-zero through five reference table.
set -euo pipefail
if [[ $# != 1 && $# != 2 ]]; then
    echo 'Usage: bash checks/next.sh disposable-build-dir [lower-rank-table]' >&2
    exit 2
fi
mkdir -p "$1"
build=$(cd "$1" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
export TMPDIR="$build"
for r in 1 2 3 4 5 6 7; do
    "${CXX:-c++}" -std=c++20 -Wall -Wextra -Werror -O3 -DPROJECTIVE_RANK="$r" \
        "$here/next.cpp" -o "$build/enumerate$r"
    "$build/enumerate$r" > "$build/profiles$r.txt" 2> "$build/stages$r.log"
    tail -n 1 "$build/stages$r.log"
    python3 -IBS -Werror "$here/next.py" "$build" "$r"
done
python3 -IBS -Werror "$here/next_verify.py" "$build"
if [[ $# == 2 ]]; then
    cat "$build"/coefficients{0,1,2,3,4,5}.txt | cmp - "$2"
    echo "Lower ranks matched."
fi
cmp "$build/coefficients6.txt" "$here/next_coefficients.txt"
cmp "$build/joint7.txt" "$here/next_joint.txt"
cmp "$build/whitney6.txt" "$here/next_whitney.txt"
cmp "$build/square6.txt" "$here/next_square.txt"
cmp "$build/powers6.txt" "$here/next_powers.txt"
echo "All five rank-six files matched."
