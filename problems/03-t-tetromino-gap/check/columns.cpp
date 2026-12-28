// Independent of a solver. Each recursive step covers the first open square
// in the current column. Minimise the total monomino count.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>
using Mask=std::uint64_t;
constexpr int INF=1000000000;
void check(bool ok){if(!ok)throw std::logic_error("verification failed");}
struct Transfer {
    int h; Mask column;
    std::vector<std::vector<Mask>> starts;
    std::vector<int> a,b;
    std::vector<Mask> current,next;
    std::uint64_t calls=0,leaves=0;
    explicit Transfer(int H): h(H),column((1ULL<<h)-1),starts(h),
        a(1ULL<<(2*h),INF),b(a),current{0} {
        a[0]=0;
        for(int y=0;y<h;++y){
            // x is column (0 first), y is row. bit index x*h+y.
            if(y+2<h) starts[y].push_back((7ULL | 2ULL<<h)<<y);
            if(y>0 && y+1<h) starts[y].push_back(((7ULL<<h)|2)<<(y-1));
            Mask bar=(1ULL | 1ULL<<h | 1ULL<<(2*h))<<y;
            if(y+1<h) starts[y].push_back(bar | 1ULL<<(h+y+1));
            if(y>0) starts[y].push_back(bar | 1ULL<<(h+y-1));
        }
    }
    void expand(Mask m,int cost) {
        ++calls;
        if((m&column)==column) {
            ++leaves;
            Mask dest=m>>h;
            if(b[dest]==INF) next.push_back(dest);
            b[dest]=std::min(b[dest],cost);
            return;
        }
        int y=__builtin_ctzll(~m);
        for(Mask tile:starts[y])if(!(m&tile))expand(m|tile,cost);
        expand(m | 1ULL<<y,cost+1);
    }
    void step(){
        for(Mask m:current){expand(m,a[m]);a[m]=INF;}
        current.swap(next);next.clear();a.swap(b);
    }
};
int main(){
    int h,p,k,l,bound,nmin;
    while(std::cin>>h>>p>>k>>l>>bound>>nmin){
        check(h>1 && h<=12 && p>0 && p<=100 && k>0 && k<=l && l<=200 && nmin<=l);
        Transfer T(h);std::vector<int> base,mins;
        std::cout<<"width="<<h<<" period="<<p<<" claimed_start="<<k<<" vector_base="<<l<<'\n';
        for(int n=0;n<=l+p;++n){
            if(n)T.step();
            int m=T.a[0];
            check(m>=0 && m<=n*h && (n*h-m)%4==0);
            mins.push_back(m);
            if(n==l)base=T.a;
        }
        // Deliberately compare ALL 4^h coordinates, including infinity.
        std::size_t finite=0;
        for(std::size_t i=0;i<base.size();++i){
            if(base[i]==INF)check(T.a[i]==INF);
            else {++finite;check(T.a[i]==base[i]+1);}
        }
        std::cout<<"PASS D["<<l+p<<"]=D["<<l<<"]+1 coordinates="<<base.size()<<
           " finite="<<finite<<" infinite="<<base.size()-finite<<" DFS_calls="<<T.calls<<" leaves="<<T.leaves<<"\n";
        std::cout<<"n M e\n";int best=0;
        for(int n=0;n<=l+p;++n) {
            int e=mins[n]-n/p;
            if(n>=nmin)best=std::max(best,e);
            if(n>=k && n<=l)check(mins[n+p]==mins[n]+1);
            std::cout<<n<<" "<<mins[n]<<" "<<e<<'\n';
        }
        check(mins[k-1+p]!=mins[k-1]+1);
        check(best==bound);
        std::cout<<"PASS sharp_bound="<<best<<" min_n="<<nmin<<'\n';
    }
}
