// Separate check of the high-type corner using the maximal-system census.
// Input: supports.txt and maps.txt produced by checks/basic.sh.
#include "dual_flat.hpp"
#include <fstream>
#include <sstream>
#include <string>

namespace dual {
static_assert(r==7);
constexpr int low=14;

int compress(Mask subset, Mask universe) {
    int value=0, i=0;
    while (universe) {
        int x=take(universe);
        value |= int((subset>>x)&1)<<i++;
    }
    return value;
}

struct Representative {
    Mask first=0, second=0;
    Mask weight=0;

    void assign(Mask points, std::istream& stream, int b) {
        first=points;
        Mask basis=0;
        for (Mask m=points;m && std::popcount(basis)<r;) {
            Mask candidate=basis|bit(take(m));
            if (dimension(candidate)==std::popcount(candidate)) basis=candidate;
        }
        assert(std::popcount(basis)==r);
        for (int i=0;i<b;++i) {
            Mask minus;
            stream>>minus;
            assert(stream && !(minus & ~points));
            int x=compress(minus,basis);
            if (x>=n) x ^= 2*n-1;
            second |= bit(x);
        }
        assert(std::popcount(second)==b && dimension(second)==r);
    }
};

std::vector<Representative> read(const Cube& cube, std::istream& supports, std::istream& maps) {
    std::set<Mask> observed;
    std::vector<Representative> items;
    std::string line;
    while (std::getline(supports,line)) {
        if (!line.starts_with("candidate ")) continue;
        std::istringstream row(line.substr(10));
        int a,b,area,index;
        Mask points;
        row>>a>>b>>area>>points;
        assert(row && a>=b && b>=low && area==a*b && std::popcount(points)==a);
        auto [key,weight]=cube.canonical(points);
        assert(observed.insert(key).second);
        assert(std::getline(maps,line));
        std::istringstream grouping(line);
        grouping>>index;
        assert(grouping && index>=0 && index<=int(items.size()));
        if (index==int(items.size())) {
            items.emplace_back();
            items.back().assign(points,row,b);
        }
        assert(std::popcount(items[index].first)==a && std::popcount(items[index].second)==b);
        items[index].weight+=weight;
    }
    assert(items.size()==174 && observed.size()==52777 && !std::getline(maps,line));
    return items;
}

std::vector<Mask> domains(const FlatAtlas& atlas) {
    // Absolute residues of a linear form up to signs and permutations.
    std::set<Mask> seeds;
    int v[r]{};
    auto enumerate=[&](auto self, int j, int start)->void {
        if (j<r) {
            for (v[j]=start; v[j]<=prime/2; ++v[j]) self(self,j+1,v[j]);
            return;
        }
        Mask domain=0;
        for (int x=0;x<n;++x) {
            int y=0;
            for (int i=0;i<r;++i) y+=v[i]*sign(x,i);
            if (residue(y)==1 || residue(y)==prime-1) domain|=bit(x);
        }
        if (std::popcount(domain)>=low && dimension(domain)==r)
            seeds.insert(atlas.cube.canonical(domain).first);
    };
    enumerate(enumerate,0,0);
    std::vector<Mask> result;
    for (Mask s:seeds) {
        auto images=atlas.orbit(s);
        result.insert(result.end(),images.begin(),images.end());
    }
    assert(result.size()==805395);
    return result;
}

void report(Mask rows, Mask cols, Mask symmetry, const FlatAtlas& atlas,
            const std::vector<Mask>& accepted) {
    int m=std::popcount(rows), q=std::popcount(cols);
    assert(m<=25 && m>=low && q>=low);
    // Discard every row subset contained in a hyperplane or admitting a
    // test invalid on the full row set. Mark each discarded subset once.
    std::vector<bool> bad(std::size_t(1)<<m);
    std::vector<Mask> counts(m+1);
    for (int a=low;a<=m;++a) counts[a]=atlas.binomial[m][a];
    auto discard=[&](auto self, unsigned word, int size)->void {
        if (bad[word]) return;
        bad[word]=true;
        assert(counts[size]);
        --counts[size];
        if (size>low) for (unsigned u=word;u;u&=u-1)
            self(self,word^(u&-u),size-1);
    };
    for (const auto& list:{&atlas.hyperplanes,&accepted}) for (Mask domain:*list) {
        Mask sub=domain&rows;
        if (sub!=rows && std::popcount(sub)>=low)
            discard(discard,compress(sub,rows),std::popcount(sub));
    }
    auto spanning=atlas.counts(cols);
    std::cout<<m<<" "<<q<<" "<<symmetry;
    for (int a=low;a<=m;++a) std::cout<<" "<<counts[a];
    for (int b=low;b<=q;++b) std::cout<<" "<<spanning[b-r];
    std::cout<<"\n";
}
}

int main(int argc,char** argv) {
    using namespace dual;
    assert(argc==3);
    Cube cube;
    FlatAtlas atlas(cube);
    std::ifstream supports(argv[1]), maps(argv[2]);
    auto items=read(cube,supports,maps);
    auto accepted=domains(atlas);
    for (auto [rows,cols,w] : items) {
        // The recorded classes have the shorter side last, at most 18.
        // Count actual bases of this side by unrestricted subset tests.
        Mask bases=0;
        assert(std::popcount(cols)<=18);
        for (Mask p=cols;p;p=(p-1)&cols)
            if (std::popcount(p)==r && dimension(p)==r) ++bases;
        assert(bases==atlas.counts(cols).front() && (group*bases)%w==0);
        Mask symmetry=group*bases/w;
        report(rows,cols,symmetry,atlas,accepted);
        if (std::popcount(rows)>std::popcount(cols))
            report(cols,rows,symmetry,atlas,accepted);
    }
}
