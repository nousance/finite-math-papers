// The second search stage is only needed for eight choices of the border.
#include "basic.hpp"

// If rows and columns occur in complementary pairs, fold the two halves.
// Tile the small board by rectangles on which signs factor into row and
// column signs. Each tile then unfolds to two disjoint ordinary rectangles.
struct Tile {
    Mask cells, x, y;
};

bool paired(const Rows& rows, Mask active, Mask universe, vector<Rect>& pairs) {
    while (active) {
        int i = countr_zero(active);
        active ^= bit(i);
        Mask other = active;
        while (other && (rows[i] ^ rows[countr_zero(other)]) != universe) other &= other-1;
        if (!other) return false;
        int j = countr_zero(other);
        active ^= bit(j);
        pairs.emplace_back(bit(i),bit(j));
    }
    return true;
}

bool fold(const Rows& rows, int b, Partition& p, unsigned budget) {
    Mask all=0, full=0, ordinary=0;
    for (auto word: rows) all |= word;
    for (int i=0; i<int(rows.size()); ++i) {
        if (rows[i] == all) full |= bit(i);
        else if (rows[i]) ordinary |= bit(i);
    }
    vector<Rect> x,y;
    if (!paired(rows,ordinary,all,x) || !paired(transpose(rows,b),all,ordinary,y)) return false;
    int m = x.size(), n = y.size();
    if (!m || !n || m*n > 64) return false;

    vector<Tile> tiles;
    for (Mask a=1; a<=ones(m); ++a) {
        map<Mask,Mask> groups;
        for (int j=0; j<n; ++j) {
            Mask values=0;
            for (Mask s=a; s; s &= s-1) {
                int i = countr_zero(s);
                if (rows[countr_zero(x[i].first)] & y[j].first) values |= bit(i);
            }
            groups[min(values,a^values)] |= bit(j);
        }
        for (auto [code,group] : groups) {
            for (Mask c=group; c; c=(c-1)&group) {
                Mask cells=0;
                for (Mask s=a; s; s &= s-1) cells |= c << (n*countr_zero(s));
                tiles.push_back({cells,a,c});
            }
        }
    }
    sort(tiles.begin(),tiles.end(),[](Tile u, Tile v) {
        int a = popcount(u.cells), b = popcount(v.cells);
        return a != b ? a > b : u.cells > v.cells;
    });
    vector<Tile> chosen;
    auto visit = [&](auto self, Mask need, int left, size_t begin) -> bool {
        if (!need) return true;
        for (size_t k=begin; k<tiles.size(); ++k) {
            Mask cells = tiles[k].cells;
            if (left*popcount(cells) < popcount(need)) break;
            if ((cells & need) == cells && self(self,need^cells,left-1,k+1)) {
                chosen.push_back(tiles[k]);
                return true;
            }
        }
        return false;
    };
    if (!visit(visit,ones(m*n),budget/2,0)) return false;
    p.clear();
    for (Tile t : chosen) {
        Mask cols=0, u=0, v=0;
        for (Mask s=t.y; s; s &= s-1) {
            auto [c,d] = y[countr_zero(s)];
            cols |= c|d;
        }
        Mask pattern = rows[countr_zero(x[countr_zero(t.x)].first)] & cols;
        for (Mask s=t.x; s; s &= s-1) {
            auto [i,j] = x[countr_zero(s)];
            if ((rows[countr_zero(i)] & cols) != pattern) swap(i,j);
            u |= i;
            v |= j;
        }
        // Tiles containing the first folded row partition all columns.
        if (t.x & 1) { u |= full; v |= full; }
        p.emplace_back(u,pattern);
        p.emplace_back(v,cols^pattern);
    }
    return true;
}

// Otherwise try unrestricted bipartitions of the active columns.
bool all_parts(const Rows& rows, int b, Partition& p, unsigned budget) {
    Rows left(rows.size()), right(rows.size());
    Mask all=0;
    for (Mask row : rows) all |= row;
    for (Mask mask=(all-1)&all; mask>(all^mask); mask=(mask-1)&all) {
        for (size_t i=0; i<rows.size(); ++i) {
            left[i] = rows[i] & mask;
            right[i] = rows[i] & ~mask;
        }
        auto q = basic(left,b);
        if (q.size() >= budget) continue;
        auto r = basic(right,b);
        if (q.size()+r.size() <= budget) {
            q.insert(q.end(),r.begin(),r.end());
            p.swap(q);
            return true;
        }
    }
    return false;
}

void finish(const Rows& rows, int b, Partition& p, unsigned budget) {
    if (fold(rows,b,p,budget) || all_parts(rows,b,p,budget)) return;
    flip(p);
    all_parts(transpose(rows,b),rows.size(),p,budget);
    flip(p);
}
