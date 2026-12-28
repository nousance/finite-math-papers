#pragma once

// Common types for sign relabelling and rectangle construction.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error "The finite check requires assertions"
#endif

using namespace std;
using Mask = uint64_t;
using Rows = vector<Mask>;
using Rect = pair<Mask, Mask>;
using Partition = vector<Rect>;

inline Mask bit(int i) { return Mask(1) << i; }
inline Mask ones(int n) { return ~Mask(0) >> (64-n); }

inline Rows transpose(const Rows& rows, int b) {
    Rows cols(b);
    for (int i=0; i<int(rows.size()); ++i) {
        for (Mask t=rows[i]; t; t &= t-1)
            cols[countr_zero(t)] |= bit(i);
    }
    return cols;
}

inline void flip(Partition& result) {
    for (auto& [x,y] : result) swap(x,y);
}

Partition basic(const Rows& rows, int b);
void finish(const Rows& rows, int b, Partition& p, unsigned budget);
