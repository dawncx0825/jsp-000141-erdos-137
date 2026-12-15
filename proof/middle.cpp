// Exact finite check. Invocation: middle 32. Smaller exponents are smoke tests.
#include <iostream>
#include <string>
#include <cstdlib>
#include <vector>
#include <cstdint>
#include <cassert>
using U=uint64_t;
std::vector<U> primes;
bool witness(U a,U p,U lo,U hi){
 U t=(p-a%p)%p;
 return t<lo && t+p>=hi && (a+t)%(p*p);
}
void all(U a,U lo,U hi){
 for(U k=lo;k<=hi;k++){
  bool ok=false;
  for(U p:primes)if(witness(a,p,k,k)){ok=true;break;}
  if(!ok){std::cerr<<"unresolved "<<a<<" "<<k<<"\n";std::exit(1);}
 }
}
struct Table{
 U p,h,offset=1;
 std::vector<U> mask;
 explicit Table(U q):p(q),h(p*p),mask(h){
  U w=0;
  for(int i=int(h)+62;i>=0;--i){
   w=(w<<1)|(!witness(i,p,18,34));
   if(U(i)<h)mask[i]=w;
  }
 }
};
int main(int argc,char**argv){
 assert(argc==2);int B=std::stoi(argv[1]);assert(B>=18 && B<=32);
 std::vector<Table> tab;
 for(U p=2;p<=10000;p++){
  bool ok=true;for(U i=2;i*i<=p;++i)if(p%i==0){ok=false;break;}
  if(!ok)continue;
  primes.push_back(p);
  if(p>=37 && p<=97)tab.emplace_back(p);
 }
 U n=0,m=0;
 for(U a=1;a<=U(1)<<B;a+=64){
  U w=~U(0);
  for(auto &t:tab){
   w&=t.mask[t.offset];t.offset+=64;
   if(t.offset>=t.h)t.offset-=t.h;
  }
  while(w){
   U x=a+__builtin_ctzll(w);w&=w-1;++n;
   bool found=false;
   for(U p:primes)if(p>97&&witness(x,p,18,34)){found=true;break;}
   if(found)continue;
   ++m;all(x,18,34);
  }
 }
 std::cout<<"18..34 "<<(U(1)<<B)<<" "<<n<<" "<<m<<" 0\n";
 for(U a=1;a<=U(1)<<18;++a)all(a,35,127);
 std::cout<<"35..127 "<<(U(1)<<18)<<" 0\n";
}
