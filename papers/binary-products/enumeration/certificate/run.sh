#!/bin/bash
# Write the certificate of the table C5 for Lean again, in SCRATCH/out, and compare it with the files in the project.
# Needs Python 3.10 or later and a C++20 compiler. It takes about 15 seconds.
set -e; cd "$(dirname "$0")"; : "${SCRATCH:?set SCRATCH to a scratch directory}"; export PYTHONDONTWRITEBYTECODE=1
mkdir -p "$SCRATCH/out/Review/BinaryProductProof" "$SCRATCH/out/Review/ProductTableFive"
g++ -std=c++20 -O2 -DR=6 orbits.cpp -o "$SCRATCH/orbits6"; "$SCRATCH/orbits6" > "$SCRATCH/orbits6.txt"
python3 five.py; python3 emit.py; python3 statement.py
L=$PWD/../../../..; cd "$SCRATCH/out"; n=0
for f in $(find Review -type f); do cmp "$f" "$L/$f"; n=$((n+1)); done; echo "$n files equal those in the project"
