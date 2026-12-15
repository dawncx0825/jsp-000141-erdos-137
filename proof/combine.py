from pathlib import Path
from itertools import product
from math import prod,isqrt,gcd
from verify import read
assert __debug__
def simple(v):
 for p in (2,3):
  while not v%p:v//=p
 i=5
 while i*i<=v:
  if v%i==0:
   v//=i
   if v%i:return i
   while not v%i:v//=i
  i+=2
 return None if v==1 else v
def square():
 for x in sorted(read(84)-{1}):
  if x%3==0 or x*x>2**68: continue
  print('square',x,x*x,simple(x*x-1))
  assert bool(simple(x*x-1))==(x!=7)
def combinatorial():
 for k in range(3,14):
  ps=[p for p in (5,7,11) if p<k]
  n=0;no=[]
  for r in product(*[range(min(p,k-p)) for p in ps]):
   n+=1; holes={i for p,v in zip(ps,r) for i in range(v,k,p)}
   if not any({i-1,i,i+1}.isdisjoint(holes) for i in range(1,k-1)):no.append(r)
  print(k,ps,n,len(no),no)
  assert bool(no)==(k==13)
  if k<=12:
   for a in range(1,49):
    v=prod(range(a,a+k))
    assert any(v%p==0 and v%(p*p) for p in range(2,61) if all(p%i for i in range(2,isqrt(p)+1)))
square()
combinatorial()
