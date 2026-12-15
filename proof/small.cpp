// All centers N even or divisible by 3. Search N=c*b^3*x^2.
#include <iostream>
#include <string>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <cmath>
#include <cassert>
#include <numeric>
#include <algorithm>
using U=uint64_t;
using W=__uint128_t;
struct Prime{U p,i,lim,cut;};
std::vector<Prime> primes;
bool perfect(U n){
 U x=std::sqrt(double(n));
 while(x*x>n)--x;
 while((x+1)*(x+1)<=n)++x;
 if(x*x==n)return true;
 U y=std::cbrt(double(n));
 while(y*y*y>n)--y;
 while((y+1)*(y+1)*(y+1)<=n)++y;
 return y*y*y==n;
}
bool good(U n){
 while(n%2==0)n/=2;
 while(n%3==0)n/=3;
 for(auto d:primes){
  if(n<d.cut)break;
  if(n*d.i<=d.lim){
   n/=d.p;
   if(n%d.p)return false;
   do{n/=d.p;}while(n%d.p==0);
  }
 }
 return perfect(n);
}
void run(U c,int B){
 U H=U(1)<<B;
 U cap=1;while(c*(cap+1)*(cap+1)*(cap+1)<=H)cap++;
 std::vector<bool> sf(cap+1,true);
 for(U i=2;i*i<=cap;i++)for(U j=i*i;j<=cap;j+=i*i)sf[j]=false;
 U total=0,eligible=0,pass=0,pair=0,hit=0;
 for(U b=1;b<=cap;b++)if(sf[b]&&std::gcd(c,b)==1){
  U f=c*b*b*b;
  U top=std::sqrt(double(H/f));
  while(top*top>H/f)--top;
  while((top+1)*(top+1)<=H/f)++top;
  for(U x=1;x<=top;x++){
   if((c%2==0&&x%2==0)||(c%3==0&&x%3==0))continue;
   U n=f*x*x;if(n==1)continue;
   ++total;
   if(n%2&&n%3)continue;
   ++eligible;
   bool ok=true;
   for(auto d:primes){
    if(d.p>43)break;
    U a=(n-1)*d.i,h=(n+1)*d.i;
    if((a<=d.lim&&a*d.i>d.lim)||(h<=d.lim&&h*d.i>d.lim)){ok=false;break;}
   }
   if(!ok)continue;
   ++pass;
   if(!good(n+1))continue;
   ++pair;
   if(!good(n-1))continue;
   ++hit;std::cout<<"hit "<<n<<"\n";
  }
 }
 std::cout<<"c B all eligible sieve plus hits "<<c<<" "<<B<<" "<<total<<" "<<eligible<<" "<<pass<<" "<<pair<<" "<<hit<<std::endl;
}
int main(int argc,char**argv){
 for(U p=5;p<=5500;p+=2){
  bool prime=true;for(U q=3;q*q<=p;q+=2)if(p%q==0){prime=false;break;}
  if(!prime)continue;
  U inv=1;for(int i=0;i<6;++i)inv*=2-p*inv;
  assert(inv*p==1);
  primes.push_back({p,inv,~U(0)/p,p*p*p*p*p});
 }
 assert(primes.back().cut>(U(1)<<62)+1);
 assert(argc==2);
 int B=std::stoi(argv[1]);assert(B>=12&&B<=62);
 run(1,std::min(B,52));run(3,std::min(B,59));run(6,std::min(B,53));run(2,B);
}
