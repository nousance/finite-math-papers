// Count shorter-side spanning point sets and their compatible projective tests.
// No completions or pivot-prefix profiles are required. See arguments/Dual.md.
#include "dual_flat.hpp"
#include <limits>
#include <thread>
#include <unordered_map>

#ifndef DUAL_THREADS
#define DUAL_THREADS 1
#endif
static_assert(DUAL_THREADS >= 1 && DUAL_THREADS <= 4);

namespace dual {
using Counts = std::vector<Mask>;
using Index = std::unordered_map<Mask,unsigned>;

template<class F> void parallel(std::size_t count, F task) {
    std::vector<std::thread> pool;
    for (int k=0; k<DUAL_THREADS; ++k) {
        pool.emplace_back([=,&task] {
            for (std::size_t i=count*k/DUAL_THREADS; i<count*(k+1)/DUAL_THREADS; ++i)
                task(i);
        });
    }
    for (auto& worker:pool) worker.join();
}

struct Node {
    Mask points, tests;
    unsigned weight;
};

struct Grow {
    const Cube& cube;
    const FlatAtlas& atlas;
    std::array<Index,n+1> seen;
    std::array<std::vector<Node>,n+1> nodes;
    std::vector<Counts> profiles;

    Grow(const Cube& c,const FlatAtlas& f):cube(c),atlas(f) {}

    // Use the same original row basis throughout a subtree, without
    // requiring its points to remain the first ones in a canonical order.
    void extend(const Tests& t, Mask p, Mask q, int size, Mask removable) {
        if (size==std::popcount(q)) return;
        for (Mask unused=all^p; unused;) {
            int x=take(unused);
            Mask next=q&t.valid[x];
            if (std::popcount(next)<=size) continue;
            Mask replaceable=removable|bit(x)|t.exchange[x];
#ifndef DUAL_ALTERNATE
            if (!cube.chosen(p|bit(x), replaceable, x)) continue;
#endif
            auto [rep,w]=cube.canonical(p|bit(x));
            auto& children=nodes[size+1];
            assert(children.size()<std::numeric_limits<unsigned>::max());
            if (seen[size+1].emplace(rep,children.size()).second) {
                children.push_back({rep,next,unsigned(w)});
                extend(t,p|bit(x),next,size+1,replaceable);
            }
        }
    }

    void generate() {
        std::map<Mask,int> bases{{0,1}};
        for (int k=1; k<=r; ++k) {
            std::map<Mask,int> layer;
            for (auto [base,w] : bases) for (Mask unused=all^base; unused;) {
                int x=take(unused);
                auto [rep,weight]=cube.canonical(base|bit(x));
                layer.emplace(rep,weight);
            }
            Mask total=0;
            for (auto [p,w]:layer) total+=w;
            assert(total==atlas.binomial[n][k]);
            bases.swap(layer);
        }
        for (auto [p,w]:bases) {
            Tests t;
            if (!t.init(p)) continue;
            seen[r].emplace(p,nodes[r].size());
            nodes[r].push_back({p,all,unsigned(w)});
            extend(t,p,all,r,0);
        }
        auto full=atlas.counts(all);
        for (int k=r; k<=n && !nodes[k].empty(); ++k) {
            Mask total=0;
            for (const auto& node:nodes[k]) {
                assert(total<=~Mask(0)-node.weight);
                total+=node.weight;
            }
            assert(total<=full[k-r] && (k>r || total==full[0]));
            std::cerr<<"rank "<<r<<" size "<<k<<" orbits "<<nodes[k].size()
                     <<" eligible "<<total<<"\n";
        }
    }

    // Signed coordinate changes on test masks preserve spanning numbers.
    // Further pool equal vectors of spanning numbers, retaining row weights.
    void groupTests() {
        Index raw, classes;
        for (const auto& layer:nodes) for (const auto& v:layer)
            if (!raw.contains(v.tests)) {
                Mask q=cube.canonical(v.tests).first;
                auto [it,inserted]=classes.emplace(q,classes.size());
                raw.emplace(v.tests,it->second);
            }
        std::vector<Mask> tests(classes.size());
        for (auto [q,i]:classes) tests[i]=q;
        std::vector<Counts> spans(tests.size());
        parallel(tests.size(),[&](std::size_t i){
            assert(dimension(tests[i])==r);
            spans[i]=atlas.counts(tests[i]);
        });
        std::map<Counts,unsigned> order;
        for (const auto& span:spans) order.emplace(span,0);
        for (auto& [span,j]:order) {
            j=profiles.size();
            profiles.push_back(span);
        }
        for (auto& [q,i]:raw) i=order.at(spans[i]);
        for (auto& layer:nodes) for (auto& v:layer) v.tests=raw.at(v.tests);
        std::cerr<<"rank "<<r<<" dual masks "<<raw.size()<<" signed classes "
                 <<classes.size()<<" spanning profiles "<<profiles.size()<<"\n";
    }

    // Count spanning row subsets by deletion. An eligible child always
    // has eligible spanning parents, since deleting points only adds tests.
    void rowCounts() {
        std::vector<unsigned> prev;
        for (int k=r; k<=n && !nodes[k].empty(); ++k) {
            int width=k-r+1;
            const auto& layer=nodes[k];
            const auto& parents=seen[k-1];
            std::vector<unsigned> current(layer.size()*width);
            parallel(layer.size(),[&](std::size_t index){
                std::array<Mask,n> sums{};
                auto* out=current.data()+index*width;
                out[width-1]=1;
                if (k==r) return;
                Mask p=layer[index].points;
                for (Mask m=p;m;) {
                    Mask smaller=p^bit(take(m));
                    auto it=parents.find(cube.canonical(smaller).first);
                    if (it==parents.end()) {
                        assert(dimension(smaller)<r);
                        continue;
                    }
                    auto* row=prev.data()+std::size_t(it->second)*(width-1);
                    for (int j=0;j<width-1;++j) sums[j]+=row[j];
                }
                for (int j=0;j<width-1;++j) {
                    Mask d=k-r-j;
                    assert(sums[j]%d==0 && sums[j]>0 && sums[j]/d<=atlas.binomial[k][r+j]);
                    assert(sums[j]/d<=std::numeric_limits<unsigned>::max());
                    out[j]=unsigned(sums[j]/d);
                }
            });
            Index{}.swap(seen[k-1]);
            std::vector<Counts> histogram(profiles.size(),Counts(width));
            for (std::size_t i=0;i<layer.size();++i) {
                auto& h=histogram[layer[i].tests];
                for (int j=0;j<width;++j) {
                    Mask term=Mask(layer[i].weight)*current[i*width+j];
                    assert(h[j]<=~Mask(0)-term);
                    h[j]+=term;
                }
            }
            for (std::size_t i=0;i<histogram.size();++i) {
                if (!histogram[i].back()) continue;
                std::cout<<r<<" "<<k<<" "<<profiles[i].size()+r-1;
                for (auto v:profiles[i]) std::cout<<" "<<v;
                for (auto v:histogram[i]) std::cout<<" "<<v;
                std::cout<<"\n";
            }
            prev.swap(current);
            std::vector<Node>().swap(nodes[k]);
            std::cerr<<"rank "<<r<<" row counts through size "<<k<<"\n";
        }
    }
};
}

int main() {
    dual::Cube cube;
    dual::FlatAtlas atlas(cube);
    dual::Grow search(cube,atlas);
    search.generate();
    search.groupTests();
    search.rowCounts();
}
