/*
 * Direct generation by positive row lengths and multiplicities.
 * Compute actual neighbors by a deletion followed by an addition in either
 * component. No staircase lift, union classification, or p_4 is used to
 * enumerate vertices, edges, or edge counts. For smaller h we also compare
 * every labelled edge, after ranking the four gap/multiplicity labels.
 * All integer encodings retain the entire key, with no probabilistic tests.
 */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int MAXP=96;
using Rows=array<int,MAXP>; // counts of each positive row length
using Shapes=vector<Rows>;
using Pair=array<Rows,2>;
using LabelMap=map<string,uint32_t>;
using U64=uint64_t;
int tri(int a){return a*(a+1)/2;}
void need(bool v){if(!v) throw runtime_error("independent check failed");}

// Fill remaining rows with exactly r distinct positive lengths >= low.
void gen(int total,int r,int low,Rows& mult,Shapes& out){
    if(!r){if(!total)out.push_back(mult);return;}
    for(int a=low; r*a+tri(r-1)<=total; ++a){
        need(a+2<MAXP);
        int rest=(r-1)*a+tri(r-1);
        for(int c=1;c*a+rest<=total;++c){
            mult[a]=c;
            gen(total-a*c,r-1,a+1,mult,out);
        }
        mult[a]=0;
    }
}

template<class F> void each_vertex(int q,int t,F func){
    for(int a=0;a<=t;++a){
        int b=t-a;
        for(int s=tri(a);s<=q-tri(b);++s){
            Shapes left,right;
            Rows rows{};
            gen(s,a,1,rows,left);
            gen(q-s,b,1,rows,right);
            for(auto& x:left) for(auto& y:right) func(Pair{x,y});
        }
    }
}

int largest(const Rows& x){
    int a=MAXP-1;while(a&&!x[a])--a;
    return a;
}
string key(const Pair& p,int k){
    string s(1,0);
    for(int side=0;side<2;++side){
        const auto& w=p[side]; int j=0,prev=0;
        vector<int> gap,rep;
        for(int a=largest(w);a>0;--a) if(w[a]){
            if(j) gap.insert(gap.end(),prev-a-1,j);
            rep.insert(rep.end(),w[a]-1,j);
            prev=a; ++j;
        }
        if(j)gap.insert(gap.end(),prev-1,j);
        if(!side)s[0]=static_cast<char>(64+j-k);
        for(int u:gap)s.push_back(static_cast<char>(u));
        s.push_back(0);
        for(int u:rep)s.push_back(static_cast<char>(j-u));
        s.push_back(0);
    }
    return s;
}
struct Graph {
    U64 vertices=0,edges=0;
    vector<U64> ids;
    LabelMap labels;
};
Graph compute(int k,int h,bool product,bool detail){
    int q=k*(k+int(product))+h,t=0;
    while ((t+2)*(t+2)<=4*q+1) ++t;
    Graph g;
    if(detail){
        each_vertex(q,t,[&](const Pair& p){need(g.labels.emplace(key(p,k),0).second);});
        uint32_t id=0;
        for(auto& e:g.labels)e.second=id++;
    }
    U64 ordered=0;
    each_vertex(q,t,[&](Pair p){
        ++g.vertices; uint32_t x=detail?g.labels.at(key(p,k)):0;
        for(int d=0;d<2;++d){
            auto& r=p[d];
            for(int a=largest(r);a>0;--a)if(r[a]){
                int drop=int(r[a]==1)-int(a>1&&!r[a-1]);
                --r[a]; if(a>1)++r[a-1];
                int self=0;
                for(int s=0;s<2;++s){
                    auto& u=p[s];int lim=largest(u);
                    for(int b=0;b<=lim;++b)if(!b||u[b]){
                        int gain=int(!u[b+1])-int(b>0&&u[b]==1);
                        if(gain!=drop)continue;
                        if(s==d&&b==a-1){++self;continue;}
                        ++ordered;
                        if(detail){
                            if(b>0)--u[b];
                            ++u[b+1];
                            uint32_t y=g.labels.at(key(p,k));
                            need(x!=y);
                            if(x<y)g.ids.push_back((U64(x)<<32)|y);
                            --u[b+1];
                            if(b>0)++u[b];
                        }
                    }
                }
                need(self==1);
                ++r[a];if(a>1)--r[a-1];
            }
        }
    });
    need(ordered%2==0);
    g.edges=ordered/2;
    if(detail){
        need(g.vertices==g.labels.size() && g.edges==g.ids.size());
        sort(g.ids.begin(),g.ids.end());
        need(adjacent_find(g.ids.begin(),g.ids.end())==g.ids.end());
    }
    return g;
}
int main(int argc,char** argv){
    int limit=argc>1?atoi(argv[1]):14;
    int full=argc>2?atoi(argv[2]):11;
    need(limit>=0&&limit<=16&&full>=0&&full<=limit);
    cout<<"family,h,k0,k1,k2,vertices,E0,E1,E2,extra,full_label_test\n";
    for(bool prod:{false,true}) for(int h=0;h<=limit;++h){
        bool detail=h<=full;
        int k0=max(1,h+int(!prod)),k1=h+2-int(prod),k2=k1+2;
        auto x=compute(k0,h,prod,detail);
        auto y=compute(k1,h,prod,detail);
        auto z=compute(k2,h,prod,detail);
        need(x.vertices==y.vertices&&y.vertices==z.vertices&&y.edges==z.edges);
        U64 diff=prod?(h==0?0:4*h*h-2*h+2):2*h*h+h+1;
        need(x.edges==y.edges+diff);
        if(detail){
            need(x.labels==y.labels&&y.labels==z.labels);
            need(includes(x.ids.begin(),x.ids.end(),y.ids.begin(),y.ids.end()));
            need(y.ids==z.ids);
        }
        cout<<(prod?"product":"square")<<','<<h<<','<<k0<<','<<k1<<','<<k2<<','<<x.vertices
            <<','<<x.edges<<','<<y.edges<<','<<z.edges<<','<<diff<<','<<detail<<endl;
    }
    cerr<<"All checks passed. Counts through h="<<limit<<", labelled edges through h="<<full<<".\n";
}
