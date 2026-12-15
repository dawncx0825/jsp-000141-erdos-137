#include <algorithm>
#include <iostream>
#include <string>
#include <cstdlib>
#include <numeric>
#include <vector>
#include <cstdint>
#include <map>
#include <cassert>
#include <cmath>
using U=uint64_t;using W=__uint128_t;
constexpr int M=30030;
struct Slot {int l=99,r=99;};
struct Div {U p,pp;};
std::vector<Div> primes;
U root(W y){
 U x=std::sqrt(double(y));
 while(W(x)*x>y)--x;
 while(W(x+1)*(x+1)<=y)++x;
 return x;
}
void print(W x){if(x>=10)print(x/10);std::cout<<int(x%10);}
U cube(U n){return n*n*n;}
bool sf[1<<21];
void run(int c,int B,const std::vector<Slot>& tab){
 U total=0,pass=0,final=0,bcount=0;
 for(U b=1;b<(1<<21);b++){
  if(!sf[b]||std::gcd(U(c),b)!=1)continue;
  W f=W(c)*cube(b);
  U t=b/std::gcd(b,U(6));
  W bound=std::max(W(1)<<44,(W(1)<<B)/root(cube(t)));
  if(f>bound)continue;
  ++bcount;
  U cap=root(bound/f),g=f%M;
  total+=cap;
  for(U a=1;a<=std::min(U(M),cap);a++){
   auto v=tab[g*a*a%M];
   if(v.l==99||std::gcd(U(c),a)!=1)continue;
   for(U x=a;x<=cap;x+=M){
    pass++;
    W n=f*x*x;
    if(n<=48)continue;
    W start=n-v.l;U len=v.l+v.r+1;
    bool bad=false;
    for(auto d:primes){
     // unique multiple of p at zero-based position i
     U r=start%d.pp;
     U i=(d.p-r%d.p)%d.p;
     if(i<len&&i+d.p>=len&&(r+i)%d.pp!=0){bad=true;break;}
    }
    if(!bad){
     ++final;std::cout<<"possible "<<c<<" "<<B<<" ";print(n);std::cout<<" "<<v.l<<" "<<v.r<<"\n";
    }
   }
  }
 }
 std::cout<<"group "<<c<<" "<<B<<" "<<bcount<<" "<<total<<" "<<pass<<" "<<final<<std::endl;
}
int main(int argc,char**argv){
 assert(argc==2);int top=std::stoi(argv[1]);
 std::map<std::pair<int,int>,std::vector<Slot>> groups;
 int c,B,r,j,k;
 while(std::cin>>c>>B>>r>>j>>k){
  assert(M%c==0&&B<=80&&c>=5&&j>=1&&j<=k-2&&k<=17);
  auto& tab=groups[{c,std::min(B,top)}];
  if(tab.empty())tab.resize(M);
  auto &v=tab.at(r);v.l=std::min(v.l,j);v.r=std::min(v.r,k-1-j);
 }
 assert(std::cin.eof()&&!groups.empty());
 for(U p=17;p<=997;p++){
  bool ok=true;for(U j=2;j*j<=p;++j)if(p%j==0){ok=false;break;}
  if(ok)primes.push_back({p,p*p});
 }
 std::fill(sf,sf+(1<<21),true);
 for(U i=2;i*i<(1<<21);++i)for(U j=i*i;j<(1<<21);j+=i*i)sf[j]=false;
 for(auto &kv:groups)run(kv.first.first,kv.first.second,kv.second);
}
