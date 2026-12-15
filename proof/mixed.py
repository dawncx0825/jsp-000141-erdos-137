from constants import Q,lo,hi,G,L,U
from math import gcd
# Use exact signed interval endpoints with outward rounding.
def logb(x,upper=True):
    if x<1:return -logb(1/x,not upper)
    return (hi if upper else lo)(x)
def F(x,k=1):return k*x*logb(x,k>0) if x else 0
q=Q(3,25); l=Q(3,10)
bands=[(q,l,1),(l,Q(1),2)]
R=2-l-q
K=0
for a,b,r in bands:
 K+=Q(r*r,2)*(F(b)+F(a,-1)+F(b-a,-1)+(b-a)*(hi(12)/2-G))
 for c,d,s in bands:
  if b==c:K+=Q(r*s,2)*(F(d-a,-1)+F(c-a)+F(d-b)+F(c-b,-1))
  K+=Q(r*s,4)*(F(b+d)+F(b+c,-1)+F(a+d,-1)+F(a+c))
  for p,t in [(2,2),(2,4),(2,8),(3,3)]:
   K+=r*s*hi(p)/2*max(Q(0),min(b,d/t)-max(a,c/t))
K=K/R+U/6+Q('.00009')
def rate(w,d,upper):
    z=w/d
    assert l<=z<=1 and q<=w<=l and w/l<=2-d
    g=d*(z-l)+w*logb(1/z,upper)
    g+=w-q+w/2*logb(l*q/(w*w),upper)
    return 2*(g-w*logb(Q(2),not upper))/R
Y=rate(Q(11,50),Q(1,2),False)
Yu=rate(Q(11,50),Q(1,2),True)
Z=rate(Q(1,4),Q(2,3),False)
A=Y-Q(1,6);Au=Yu-Q(1,6)
D=2*(1-l)/R
assert K<Q('.4066') and A>Q('.0429') and Z-Yu>Au/2
assert Yu+D<26*A
print("K < 0.4066, A > 0.0429, Z-Y > A/2, sum exponent < 26")
for i,row in enumerate([[67.1,58.5,42.1],[61.7,53,36.7],[51.3,42.7,26.4]]):
 for j,lim in enumerate(row):
  C=K+[D,D/2+Yu,Yu][i]*U+[D,D/2+Yu,Yu][j]*hi(3)
  assert C<Q(str(lim))*A*L
  print("orders",i,j,"log2 cap",lim)
assert K+D*U+D/2*hi(3)<51*A*L
assert Q('0.00009')**3*2**44>1
print("all powerful triples below 2^51, weighted estimates used above 2^44")
assert Yu<Q('.21') and Q('.3')*Y>Au
for r,v in [(5,114),(7,138),(11,170),(13,182),(35,252)]:
 assert 10*Yu*hi(Q(r,4)) +20*Yu*U < v*A*L
assert 2**6<3**5 and 2**Q(1,1)==2
print("increments for the block test passed")
assert (Yu+D)*10<256*A
