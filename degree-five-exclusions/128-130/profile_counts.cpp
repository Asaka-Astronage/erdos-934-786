// Independent search: choose vertex multiplicities before matching internal edge stubs.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <set>
#include <string>
#include <utility>
#include <vector>

using Vec = std::array<int,32>;
using Perm = std::array<int,32>;
using Group = std::pair<int,int>;  // sizes on the 2-mask and complementary 3-mask
const int full = 31;
int pop(int m) { return __builtin_popcount(static_cast<unsigned>(m)); }

struct Search {
    int J, n1, n2, n3, n4, n5, free_leaves;
    std::vector<int> pairs, bits;
    std::vector<Perm> perms;
    std::vector<Group> groups;
    Vec counts{}, stubs{}, spent{};
    std::set<Vec> answers;

    Search(int j, int a, int b, int c, int d, int e)
        : J(j), n1(a), n2(b), n3(c), n4(d), n5(e), free_leaves(d-4*a) {
        std::array<int,5> perm{0,1,2,3,4};
        do {
            Perm p{};
            for(int m=0;m<=full;++m)
                for(int v=0;v<5;++v)
                    if(m&(1<<v)) p[m] |= 1<<perm[v];
            perms.push_back(p);
        } while(std::next_permutation(perm.begin(),perm.end()));
        for(int m=1;m<full;++m) {
            if(pop(m)==1) bits.push_back(m);
            if(pop(m)==2) pairs.push_back(m);
        }
        counts[full]=n5;
    }

    // Cross edges go from k points of degree 3 to l points of degree 2.
    // Each left point needs at least max(0,3-l) free leaves. The right-point
    // neighborhoods contain at most one occurrence of each left pair.
    int min_left(int k, int l) const {
        return std::max({0, 3*k-2*l, 3*k-k*l, 3*k-l-k*(k-1)/2,
                         k*std::max(0,3-l)});
    }

    void run() { choose_groups(10,n2,n3,{n2,n3},free_leaves); }

    void choose_groups(int slots, int kr, int lr, Group upper, int leaves) {
        if(!kr && !lr) {
            // Fix representatives for the placements of the nonzero groups.
            std::vector<int> stabilizer(perms.size());
            for(size_t i=0;i<perms.size();++i) stabilizer[i]=static_cast<int>(i);
            place(0,0,stabilizer);
            return;
        }
        if(!slots) return;
        for(int k=std::min(upper.first,kr);k>=0;--k) {
            if(k*slots<kr) break;
            int hi=(k==upper.first)?std::min(upper.second,lr):lr;
            for(int l=hi;l>=0;--l) {
                if(!k && !l) continue;
                if(k*slots==kr && l*slots<lr) break;
                int need=min_left(k,l);
                if(need>leaves) continue;
                groups.emplace_back(k,l);
                choose_groups(slots-1,kr-k,lr-l,{k,l},leaves-need);
                groups.pop_back();
            }
        }
    }

    // Place all copies of one group size at once, as an unlabeled subset.
    void place(size_t start,int used,const std::vector<int>& stabilizer) {
        if(start==groups.size()) { assign_leaves(0,n1,free_leaves); return; }
        size_t end=start+1;
        while(end<groups.size() && groups[end]==groups[start]) ++end;
        int count=static_cast<int>(end-start);
        int avail=1023^used;
        for(int sub=avail;sub;sub=(sub-1)&avail) {
            if(pop(sub)!=count) continue;
            std::vector<int> next;
            bool least=true;
            for(int idx:stabilizer) {
                int mapped=0;
                for(int t=0;t<10;++t) if(sub&(1<<t)) {
                    int s=perms[idx][pairs[t]];
                    int i=static_cast<int>(std::lower_bound(pairs.begin(),pairs.end(),s)-pairs.begin());
                    mapped|=1<<i;
                }
                if(mapped<sub) {least=false; break;}
                if(mapped==sub) next.push_back(idx);
            }
            if(!least) continue;
            auto [k,l]=groups[start];
            for(int i=0;i<10;++i) if(sub&(1<<i)) {
                counts[pairs[i]]=k; counts[full^pairs[i]]=l;
            }
            place(end,used|sub,next);
            for(int i=0;i<10;++i) if(sub&(1<<i))
                counts[pairs[i]]=counts[full^pairs[i]]=0;
        }
    }

    void assign_leaves(int pos,int stars,int free) {
        if(pos==5) {
            if(stars || free) return;
            Vec key;
            bool init=false;
            for(const auto &p:perms) {
                Vec candidate;
                for(int m=0;m<=full;++m) candidate[m]=counts[p[m]];
                if(!init || candidate<key) {key=candidate;init=true;}
            }
            if(answers.count(key)) return;
            for(int v:bits) {
                int incid=16;
                for(int m=1;m<=full;++m) if(m&v) incid-=counts[m];
                spent[v]=incid;
            }
            // Every saturated star uses four leaves missing its own direction.
            stubs.fill(0);
            for(int v:bits) stubs[full^v]=counts[full^v]-4*counts[v];
            if(choose_cross(0,free_leaves)) answers.insert(key);
            return;
        }
        int v=bits[pos], base=n5+n4;
        for(int s:pairs) base+=((s&v)?counts[s]:counts[full^s]);
        for(int c=0;c<=stars;++c) for(int f=0;f<=free;++f) {
            int incidence=16-(base-3*c-f);
            if(incidence<0 || incidence>J) continue;
            counts[v]=c;
            counts[full^v]=4*c+f;
            assign_leaves(pos+1,stars-c,free-f);
        }
        counts[v]=counts[full^v]=0;
    }

    bool choose_cross(int idx,int left_budget) {
        if(idx==10) return match();
        int s=pairs[idx], r=full^s;
        int k=counts[s], l=counts[r];
        // h is the unknown number of ordinary complementary edges.
        for(int lost=min_left(k,l);lost<=std::min(3*k,left_budget);++lost) {
            if(k>lost && l<3) continue;
            int h=3*k-lost;
            if(h>2*l) continue;
            stubs[s]=lost;
            stubs[r]=2*l-h;
            if(choose_cross(idx+1,left_budget-lost)) return true;
        }
        return false;
    }

    bool match() {
        // Use the least-flexible occupied mask first. Each positive edge
        // consumes one stub at both ends and an overlap at its shared directions.
        int first=0, fewest=32;
        for(int m=1;m<full;++m) if(stubs[m]) {
            int choices=0;
            for(int t=1;t<full;++t) if(stubs[t] && (t|m)==full && (t&m))
                ++choices;
            if(!choices) return false;
            if(choices<fewest) {first=m;fewest=choices;}
        }
        if(!first) return true;
        for(int t=1;t<full;++t) {
            int both=first&t;
            if(!stubs[t] || (first|t)!=full || !both) continue;
            bool fits=true;
            for(int v:bits) if((both&v) && spent[v]>=J) fits=false;
            if(!fits) continue;
            --stubs[first]; --stubs[t];
            for(int v:bits) if(both&v) ++spent[v];
            bool ok=match();
            for(int v:bits) if(both&v) --spent[v];
            ++stubs[first]; ++stubs[t];
            if(ok) return true;
        }
        return false;
    }
};

int main(int argc,char**argv) {
    if(argc!=7) return 2;
    Search s(std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),std::stoi(argv[4]),
             std::stoi(argv[5]),std::stoi(argv[6]));
    s.run();
    for(const auto &row:s.answers) {
        for(int i=0;i<32;++i) std::cout<<row[i]<<(i==31?'\n':' ');
    }
}
