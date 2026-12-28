// Partition the ones after every choice of the positive pivot row and column.
#include "basic.hpp"

bool cover(Mask y, const Partition& p, Mask& solution) {
    if (!y) return true;
    Mask first = y & -y;
    for (int k=0; k<int(p.size()); ++k) {
        Mask v = p[k].second;
        if ((v & first) && !(v & ~y) && cover(y^v,p,solution)) {
            solution |= bit(k);
            return true;
        }
    }
    return false;
}

// Build a common disjoint-union basis for the row supports, smallest first.
Partition rows_only(const Rows& rows) {
    vector<int> order;
    for (int i=0; i<int(rows.size()); ++i) if (rows[i]) order.push_back(i);
    sort(order.begin(),order.end(),[&](int i, int j) {
        int a = popcount(rows[i]), b = popcount(rows[j]);
        return a != b ? a < b : i < j;
    });
    Partition p;
    for (int i:order) {
        Mask terms = 0;
        if (cover(rows[i], p, terms)) {
            for (; terms; terms &= terms-1) p[countr_zero(terms)].first |= bit(i);
        } else {
            p.emplace_back(bit(i),rows[i]);
        }
    }
    return p;
}

Partition basic(const Rows& rows, int b) {
    Partition p = rows_only(rows), q = rows_only(transpose(rows,b));
    if (q.size() >= p.size()) return p;
    flip(q);
    return q;
}

bool two_parts(const Rows& rows, int b, Partition& p, unsigned budget) {
    Rows first(rows.size()), second(rows.size());
    vector<Mask> masks;
    for (Mask y: rows) {
        if (y) masks.push_back(y);
        for (Mask z: rows) {
            masks.push_back(y^z);
            masks.push_back(y&z);
        }
    }
    for (int j=0;j<b;++j) masks.push_back(bit(j));
    sort(masks.begin(),masks.end());
    masks.erase(unique(masks.begin(),masks.end()),masks.end());
    for (auto mask : masks) {
        if (!mask) continue;
        for (int i=0;i<int(rows.size());++i) {
            first[i] = rows[i] & mask;
            second[i] = rows[i] & ~mask;
        }
        auto q = basic(first,b);
        if (q.size() >= p.size()) continue;
        auto r = basic(second,b);
        if (q.size()+r.size() < p.size()) {
            q.insert(q.end(),r.begin(),r.end());
            p.swap(q);
            if (p.size() <= budget) return true;
        }
    }
    return false;
}

Partition solve(const Rows& rows, int b, unsigned budget) {
    auto p = basic(rows,b);
    if (p.size() <= budget || two_parts(rows,b,p,budget)) return p;
    flip(p);
    two_parts(transpose(rows,b),rows.size(),p,budget);
    flip(p);
    if (p.size() > budget) finish(rows,b,p,budget);
    return p;
}

void check(Rows remaining, const Partition& p) {
    for (auto [x,y]:p) {
        assert(x && y && !(x & ~ones(remaining.size())));
        for (; x; x &= x-1) {
            auto& row = remaining[countr_zero(x)];
            assert((row & y) == y);
            row ^= y;
        }
    }
    for (auto row: remaining) assert(!row);
}

int main(int argc, char** argv) {
    assert(argc == 2);
    constexpr unsigned budget = 12;
    ofstream log(argv[1]);
    assert(log);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int id,a,b,reps=0,pivots=0;
    map<int,int> counts;
    while (cin >> id >> a >> b) {
        assert(id == reps && a >= b && b >= 14 && a <= 64);
        Rows base(a);
        for (auto& row:base) cin >> row;
        assert(cin);
        ++reps;
        for (int i=0;i<a;++i) for (int j=0;j<b;++j) {
            ++pivots;
            Rows rows=base;
            for (auto& v : rows) {
                v ^= base[i];
                if (v&bit(j)) v ^= ones(b);
            }
            Partition p = solve(rows,b,budget);
            check(rows,p);
            assert(p.size() <= budget);
            counts[p.size()]++;
            log << id << " " << i << " " << j << " " << p.size();
            for (auto [x,y]:p) log << " " << x << " " << y;
            log << "\n";
        }
    }
    cout << reps << " representatives, " << pivots << " pivots, budget " << budget << "\n";
    cout << "Rectangles used and frequency";
    for (auto [size,n]:counts) cout << " " << size << "=" << n;
    cout << "\n";
}
