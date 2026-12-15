// Independent Gaussian specialization of OpenAI's short-vector and cone method.
// g=(1+i)T^2 S^3, |Re g|=1. Search norm(T)^2 norm(S)^3 <= 2^B.
#include <iostream>
#include <string>
#include <cstdlib>
#include <numeric>
#include <cmath>
#include <cassert>
#include <cstdint>
#include <algorithm>
using Wide=__uint128_t;
using I=__int128_t;
using L=int64_t;
using U=uint64_t;
#ifdef NDEBUG
#error assertions required
#endif
int B;

struct Count{U all=0,odd=0,prim=0,cones=0,test=0,hit=0;} stats[4];
void print(I x){if(x>9)print(x/10);std::cout<<int(x%10);}
template<int r> inline void check(I f,I n,L m){
 stats[r].test++;
 if(f==1||f==-1){
   stats[r].hit++;
   std::cout<<r<<" "<<m<<" ";print(n);std::cout<<'\n';
 }
}
template<int r> void cone(I a,I b,I c,I d,I u,I h,I v,I stop,L m){
 while(true){
  if((a>=0&&b>=0&&c>=0&&d>=0)||(a<=0&&b<=0&&c<=0&&d<=0))return;
  I w=u+2*h+v;
  if(w>stop)return;
  ++stats[r].cones;
  I e=a+b,g=b+c,l=c+d;
  I j=e+g,k=g+l;
  I f=(r==2?j:j+k);
  check<r>(f,w,m);
  // recurse towards larger endpoint, iterate towards smaller
  if(u>v){
   if constexpr(r==2)cone<2>(a,e,f,0,u,u+h,w,stop,m);
   else cone<3>(a,e,j,f,u,u+h,w,stop,m);
   u=w;h+=v;a=f;b=(r==2?g:k);c=(r==2?c:l);
  }else{
   if constexpr(r==2)cone<2>(f,g,c,0,w,v+h,v,stop,m);
   else cone<3>(f,k,l,d,w,v+h,v,stop,m);
   v=w;h+=u;d=(r==2?0:f);c=(r==2?f:j);b=e;
  }
 }
}
I power(I x,int r){I v=1;while(r--)v*=x;return v;}
bool le(I x,Wide y,int r){return Wide(power(x,r-1))<=y/Wide(x);}
I root(Wide y,int r){
 I x=I(std::pow(double(y),1.0/r));
 assert(x>0&&x<(I(1)<<68));
 while(!le(x,y,r))--x;
 while(le(x+1,y,r))++x;
 return x;
}
template<int r> void run(){
 L cut=root(I(1)<<(B-10),5)*4;
 auto fits=[](I n){
   I t=I(1)<<(B-10),p=n*n*n;
   return n*n<=(t/p)*1024+(t%p)*1024/p;
 };
 while(fits(cut+1))++cut;
 assert(fits(cut));
 auto &s=stats[r];
 for(L x=0;x*x<=cut;++x)for(L y=1;x*x+y*y<=cut;++y){
   // half-plane for either short vector, t only needs one quadrant
   for(int sign=1;sign>=(r==2&&x?-1:1);sign-=2){
    ++s.all;
    L m=x*x+y*y;if(!(m&1)) continue;
    ++s.odd;if(std::gcd(x,y)!=1)continue;
    ++s.prim;
    I stop;
    if(m==1)stop=I(1)<<(B/r);
    else{
     I p=power(m,5-r),t=I(1)<<(B-10);
     assert(m>=5); Wide bound=Wide(t/p)*1024+(t%p)*1024/p;
     stop=root(bound,r);
    }
    I a=1,b=1;
    for(int i=0;i<5-r;++i){
     I t=a*x*sign-b*y;b=b*x*sign+a*y;a=t;
    }
    // f(i^j)=Re((a+ib)i^j). t free: single quadrant suffices.
    check<r>(a,1,m);
    cone<r>(a,-b,-a,r==2?0:b,1,0,1,stop,m);
    if constexpr(r==3){
      check<3>(b,1,m);
      cone<3>(b,a,-b,-a,1,0,1,stop,m);
    }
   }
 }
 std::cerr<<B<<" "<<r<<" "<<cut<<" "<<s.all<<" "<<s.odd<<" "<<s.prim<<" "<<s.cones<<" "<<s.test<<" "<<s.hit<<"\n";
}
int main(int argc,char**argv){
 assert(argc==2); B=atoi(argv[1]);assert(B>=30&&B<=132&&B%6==0);
 run<2>();run<3>();
}
