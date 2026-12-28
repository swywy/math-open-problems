// Second checker: geometric centre + three neighbours, no column recursion.
// Sweep individual cells in order. Credit 1 per T. The empty mask after
// w*n steps gives the largest possible packing; never charge monominoes.
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <stdexcept>
#include <cstdint>
#include <utility>
using namespace std;
using Cell=pair<int,int>; // (column,row)
using Bits=uint32_t;
constexpr int unreachable=-1000000;
void require(bool ok) {if(!ok)throw runtime_error("inconsistent bound or period");}
int main(){
 int w,p,k,l,c,n0;
 while(cin>>w>>p>>k>>l>>c>>n0){
  require(2<=w&&w<=12&&p>0&&p<=100&&k>=1&&l>=k&&l<=200);
  // Enumerate in a rectangle of three columns, keep all placements with
  // first cell in column 0. After shifting, no occupied index exceeds 2*w-1.
  vector<vector<Bits>> tile(w);
  array<Cell,4> dir{{{1,0},{0,1},{-1,0},{0,-1}}};
  for(int x=0;x<3;x++)for(int y=0;y<w;y++)for(int omit=0;omit<4;omit++){
    vector<Cell> s{{x,y}};
    for(int j=0;j<4;j++)if(j!=omit)s.emplace_back(x+dir[j].first,y+dir[j].second);
    bool ok=true;for(auto [u,v]:s)ok&=(0<=u&&u<3&&0<=v&&v<w);
    if(!ok)continue;
    sort(s.begin(),s.end());
    if(s[0].first!=0)continue;
    int row=s[0].second;Bits a=0;
    for(auto [u,v]:s){int off=w*u+v-row;require(0<=off&&off<=2*w);a|=Bits(1)<<off;}
    require(__builtin_popcount(a)==4 && (a&1));tile[row].push_back(a);
  }
  vector<int> score(1u<<(2*w),unreachable),dest=score,base;
  vector<Bits> states{0},out; score[0]=0;
  vector<int> gaps;
  uint64_t transitions=0;
  auto add=[&](Bits m,int v){
    ++transitions;
    if(dest[m]==unreachable)out.push_back(m);
    if(dest[m]<v)dest[m]=v;
  };
  cout<<"width="<<w<<" period="<<p<<" scalar_start="<<k<<" vector_base="<<l<<"\n";
  for(int n=0;n<=l+p;n++){
    if(n!=0)for(int y=0;y<w;y++) {
      for(Bits m:states) {
        int v=score[m];score[m]=unreachable;
        add(m>>1,v); // skip an already covered cell or declare it uncovered
        if((m&1)==0)for(auto shape:tile[y])if(!(shape&m))add((m|shape)>>1,v+1);
      }
      dest.swap(score);states.swap(out);out.clear();
    }
    if(n==l)base=score;
    int gap=w*n-4*score[0];
    gaps.push_back(gap);
    cout<<n<<" "<<gap<<" "<<gap-n/p<<'\n';
  }
  int inc=(w*p-1)/4;require(4*inc+1==w*p);
  int cnt=0;
  for(size_t i=0;i<base.size();i++){
    if(base[i]==unreachable)require(score[i]==unreachable);
    else{cnt++;require(score[i]==base[i]+inc);}
  }
  for(int n=k;n<=l;n++)require(gaps[n+p]-gaps[n]==1);
  int best=0;for(int n=n0;n<=l+p;n++)best=max(best,gaps[n]-n/p);
  require(best==c && gaps[k-1+p]!=gaps[k-1]+1);
  cout<<"PASS T_count_increment="<<inc<<" finite="<<cnt<<" infinite="<<score.size()-cnt
      <<" cell_transitions="<<transitions<<" bound="<<best<<"\n";
 }
}
