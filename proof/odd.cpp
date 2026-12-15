#include <cassert>
#include <iostream>
#include <string>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <numeric>
#include <vector>
using U=uint64_t;
using W=__uint128_t;
std::vector<U> primes;
bool good(U n){
 while(!(n&1))n/=2;
 while(n%3==0)n/=3;
 for(U p:primes){
  if(W(p)*p*p*p*p>n)break;
  if(n%p==0){
   n/=p;if(n%p)return false;
   do{n/=p;}while(n%p==0);
  }
 }
 U t=std::sqrt(double(n));while(W(t)*t>n)--t;while(W(t+1)*(t+1)<=n)++t;
 if(W(t)*t==n)return true;
 t=std::cbrt(double(n));while(W(t)*t*t>n)--t;while(W(t+1)*(t+1)*(t+1)<=n)++t;
 return W(t)*t*t==n;
}
int main(int argc,char**argv){
 assert(argc==2);int B=std::stoi(argv[1]);assert(B>=60&&B<=135);
 for(U i=5;i<=8192;i+=2){
  bool ok=true;for(U j=3;j*j<=i;j+=2)if(i%j==0){ok=false;break;}
  if(ok)primes.push_back(i);
 }
 U bs=0,total=0,sieve=0,plus=0,hits=0;
 for(U b=5;b<32768;b+=2){
  if(b%3==0)continue;
  bool sf=true;for(U i=5;i*i<=b;i+=2)if(b%(i*i)==0){sf=false;break;}
  if(!sf)continue;
  W base=W(3)<<(B-17);
  // b^9 might exceed 128 bits. Test by division after the first six powers instead.
  W g=W(b)*b*b, a=g*g;
  W top=((base/a)*32768+(base%a)*32768/a)/g;
  if(!top)break;
  ++bs;
  for(U x=1;W(x)*x*x*x<=top;x+=2){
   if(x%3==0)continue;
   ++total;
   W nn=g*x*x;
   assert(nn+1<(W(1)<<64));U n=nn;
   bool skip=false;
   for(U p:primes){
    if(p>43)break;
    if(((n+1)%p==0&&(n+1)%(p*p))||((n-1)%p==0&&(n-1)%(p*p))){skip=true;break;}
   }
   if(skip)continue;
   ++sieve;if(!good(n+1))continue;
   ++plus;if(!good(n-1))continue;
   ++hits;std::cout<<"hit "<<n<<"\n";
  }
 }
 std::cout<<B<<" kernels total sieve plus hits "<<bs<<" "<<total<<" "<<sieve<<" "<<plus<<" "<<hits<<"\n";
}
