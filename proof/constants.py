"""Rational endpoint certificates. Python 3.9+, no optimization."""
from fractions import Fraction as Q
from math import isqrt
assert __debug__
def ln(x):
    x=Q(x); assert x>=1
    z=(x-1)/(x+1)
    v=sum(2*z**(2*i+1)/(2*i+1) for i in range(96))
    return v,v+2*z**193/(193*(1-z*z))
def lo(x):return ln(x)[0]
def hi(x):return ln(x)[1]
L,U=ln(2)
# gamma > H_n - log(n) - 1/(2n) by strict convexity on each unit interval
# pi > 3.14159 from Machin's formula
assert 16*(Q(1,5)-Q(1,3*5**3)+Q(1,5*5**5)-Q(1,7*5**7))-4*Q(1,239)>Q('3.14159')
gamma=sum(Q(1,i) for i in range(1,257))-8*U-Q(1,512)
assert gamma>Q('.5772')
G=gamma+lo(Q('6.28318'))
assert G>Q('2.415')
