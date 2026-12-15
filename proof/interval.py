"""Direct rational flags. Bounds in units of 10**(-12) for logarithms."""
from math import isqrt
from fractions import Fraction as Q
from functools import lru_cache
assert __debug__
S=10**12
@lru_cache(None)
def unit(n,d):
    assert d<=n<=2*d
    # z=(n-d)/(n+d); powers and terms are rounded down, with a separate upper bound.
    a=n-d; b=n+d
    lo,hi=S*a//b,(S*a+b-1)//b
    x,y=lo,hi
    l=h=0
    for i in range(1,26,2):
        l+=2*x//i
        h+=(2*y+i-1)//i
        x=x*lo*lo//(S*S)
        y=(y*hi*hi+S*S-1)//(S*S)
    # At z<=1/3 the series tail from power 27 is below one unit.
    return l,h+1
assert 18*S<8*27*3**27
L,U=unit(2,1)
@lru_cache(None)
def log(n):
    i=n.bit_length()-1
    l,h=unit(n,1<<i)
    return l+i*L,h+i*U
def lo(n):return log(n)[0]
def hi(n):return log(n)[1]
primes=[n for n in range(2,512) if all(n%d for d in range(2,isqrt(n)+1))]
def check(k):
    m=k-1
    r=isqrt(m*S*S)
    lq=Q(S,4*(r+1));hq=Q(S,4*r)
    assert 512*lq>1 and hq<Q(1,4)
    h0,h1=(32*L,32*U) if k<=34 else ((18*L,18*U) if k<=127 else (2*lo(k),2*hi(k)))
    R=2*(1-lq)
    loss=S+sum(hi(i) for i in range(1,k))+sum(hi(p) for p in primes if p<k)
    mass=k*h0-loss
    assert mass>2*h1 and 2*lq*mass>2*S
    bsum=lq*sum(2*S+lo(9*m*m)-hi(4*(m*m+4*(2*i-m)**2)) for i in range(k))
    bmax=hq*(2*S+hi(9)-lo(4))
    assert bsum>R*S
    lhs=(bsum*h0-bmax*loss)/S
    fee=0
    for p in primes:
        j=p
        while j*lq<1:
            fee+=2*hi(p)*(Q(1,j)-lq)
            j*=p
    arch=-Q('2.415')*S*(1-hq)+hq*(S+hi(4)+Q(hi(m),2))
    rhs=R*(h1-Q(lo(m)-hi(4),2))+arch+fee
    assert lhs>rhs,(k,float((lhs-rhs)/S))
    return (bsum-R*S)/S,(lhs-rhs)/S
assert 2*S+lo(9)-hi(20)>Q('1.18')*S
assert lo(512)>6*S and hi(4)<Q('1.4')*S
assert Q(59,200)*22*Q('.7')>Q('4.4')
assert hi(64)-2*S<Q('.4')*lo(512)
assert Q('2.415')*(1-Q(1,80))-(S+hi(80))/(80*S)>2
for a,b in [(18,34),(35,127),(128,511)]:
    v=[check(k) for k in range(a,b+1)]
    print(a,b,len(v),*(int(min(z)*10**6) for z in zip(*v)))
