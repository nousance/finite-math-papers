// Group projectively equivalent sign matrices. Every merge has a checked witness.
#include "basic.hpp"

// Used only for sorting and pruning. A collision forces extra comparisons.
Rows distances(const Rows& rows, int width) {
    Rows colors;
    for (auto x : rows) {
        Mask code = 0;
        for (auto y : rows) {
            int d = popcount(x^y);
            code += Mask(1) << (4*min(d,width-d)%64);
        }
        colors.push_back(code);
    }
    return colors;
}

struct Input {
    int a, b;
    Rows rows, colors;
    explicit Input(istringstream& stream) {
        int area;
        Mask support;
        stream >> a >> b >> area >> support;
        assert(a >= b && a <= 64 && area == a*b && popcount(support)==a);
        rows.resize(a);
        for (int j=0; j<b; ++j) {
            Mask minus;
            stream >> minus;
            assert(stream && !(minus & ~support));
            int i=0;
            for (Mask t=support; t; t &= t-1)
                rows[i++] |= ((minus >> countr_zero(t)) & 1) << j;
        }
        string rest;
        assert(!(stream >> rest));
        colors = distances(rows,b);
    }

    Rows key() const {
        Rows result = distances(transpose(rows,b),a);
        sort(result.begin(), result.end());
        result.insert(result.end(), colors.begin(), colors.end());
        sort(result.begin()+b, result.end());
        result.push_back(a);
        result.push_back(b);
        return result;
    }
};

struct Witness {
    int i, j;
    vector<int> order;
};

struct Rep {
    int id;
    Input base;
    vector<int> anchors;
    vector<Rows> labels;
    Rows points;

    Rep(const Input& x, int index) : id(index), base(x) {
        vector<int> order(x.a);
        iota(order.begin(),order.end(),0);
        sort(order.begin(),order.end(),[&](int i, int j) {
            int s = count(x.colors.begin(),x.colors.end(),x.colors[i]);
            int t = count(x.colors.begin(),x.colors.end(),x.colors[j]);
            return s != t ? s < t : i < j;
        });
        anchors.push_back(order.front());
        Rows label(x.b);
        int classes = 1;
        for (auto i: order) {
            Mask row = x.rows[i] ^ x.rows[anchors.front()];
            Rows tmp = label;
            for (int j=0; j<x.b; ++j) tmp[j] = tmp[j]*2 + ((row>>j)&1);
            auto sorted = tmp;
            sort(sorted.begin(),sorted.end());
            int distinct = unique(sorted.begin(),sorted.end())-sorted.begin();
            if (distinct > classes) {
                classes = distinct;
                label = tmp;
                sort(tmp.begin(),tmp.end());
                labels.push_back(tmp);
                anchors.push_back(i);
                if (classes == x.b) break;
            }
        }
        assert(classes == x.b);
        labels.push_back(label);
        for (auto v : x.rows) {
            Mask w = v ^ x.rows[anchors.front()];
            points.push_back(min(w,w^ones(x.b)));
        }
        sort(points.begin(),points.end());
    }

    bool match(const Input& other, Witness& out) const {
        int b = base.b;
        out.i = anchors.front();
        auto extend = [&](auto self, int d, const Rows& curr, Mask taken) -> bool {
            if (d == int(anchors.size())) {
                // The distinguished rows separate the columns. Check all signed rows.
                out.order.clear();
                for (auto value : labels.back()) {
                    int j = find(curr.begin(),curr.end(),value)-curr.begin();
                    if (j == b) return false;
                    out.order.push_back(j);
                }
                Rows images;
                for (auto v : other.rows) {
                    Mask code = v ^ other.rows[out.j], w = 0;
                    for (int j=0; j<b; ++j) w |= ((code>>out.order[j]) & 1) << j;
                    images.push_back(min(w,w^ones(b)));
                }
                sort(images.begin(),images.end());
                return images == points;
            }
            int i = anchors[d];
            int size = popcount(base.rows[i]^base.rows[out.i]);
            for (int k=0; k<other.a; ++k) {
                if (base.colors[i] != other.colors[k] || (taken & bit(k))) continue;
                Mask row = other.rows[k]^other.rows[out.j];
                for (auto word : {row, row^ones(b)}) {
                    if (popcount(word)!=size) continue;
                    Rows next(b);
                    for (int j=0; j<b; ++j) next[j] = curr[j]*2 + ((word>>j)&1);
                    Rows sorted = next;
                    sort(sorted.begin(), sorted.end());
                    if (sorted == labels[d-1] && self(self,d+1,next,taken|bit(k))) return true;
                }
            }
            return false;
        };
        for (out.j=0; out.j<other.a; ++out.j)
            if (other.colors[out.j] == base.colors[out.i] &&
                extend(extend,1,Rows(b),bit(out.j))) return true;
        return false;
    }
};

int main(int argc,char**argv) {
    assert(argc == 2);
    ofstream log(argv[1]);
    assert(log);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string line;
    map<Rows,vector<Rep>> classes;
    int next=0, total=0;
    while (getline(cin,line)) {
        if (!line.starts_with("candidate ")) continue;
        istringstream stream(line.substr(10));
        Input x(stream);
        auto& group=classes[x.key()];
        Witness w{};
        int target = -1;
        for (auto& stored:group) {
            if (stored.match(x,w)) {
                target=stored.id;
                break;
            }
        }
        if (target == -1) {
            target=next++;
            group.emplace_back(x,target);
            cout << target << " " << x.a << " " << x.b;
            for (auto v: x.rows) cout << " " << v;
            cout << "\n";
            w.i = w.j = 0;
            w.order.resize(x.b);
            iota(w.order.begin(),w.order.end(),0);
        }
        log << target << " " << w.i << " " << w.j;
        for (int j:w.order) log << " " << j;
        log << "\n";
        ++total;
    }
    cerr << total << " candidates, " << next << " signed representatives\n";
}
