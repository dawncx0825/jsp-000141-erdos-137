from math import isqrt,prod
from collections import Counter
from pathlib import Path
import sys
assert __debug__
def primes(maxp):
 a=bytearray([1])*(maxp+1)
 for d in range(2,isqrt(maxp)+1):
  if a[d]:a[d*d::d]=bytes((maxp-d*d)//d+1)
 return [i for i in range(2,len(a)) if a[i]]
ps=primes(70000)
def powerful5(v):
 for p in ps:
  if p**5>v and p>=5:break
  if v%p==0:
   v//=p
   if p>=5 and v%p:return False
   while v%p==0:v//=p
 lo,hi=0,1<<28
 while lo+1<hi:
  t=(lo+hi)//2
  if t**3<=v:lo=t
  else:hi=t
 return isqrt(v)**2==v or lo**3==v
def check(path):
 count=Counter()
 groups={tuple(map(int,line.split()[:2])) for line in open("certificates/rules17.txt")}
 checked=0
 for s in open(path):
  if s.startswith('group'):
   c,B,n,total,passed,last=map(int,s.split()[1:])
   groups.remove((c,B))
   assert last==count[c,B];checked+=last
   continue
  c,B,n,l,r=map(int,s.split()[1:])
  count[c,B]+=1
  assert (1<<80)>=n>48
  for p in ps:
   if p<5:continue
   if p<17:
    if any(v%p==0 and v%(p*p) for v in [n-1,n+1]):break
   else:
    x=n-l+(-(n-l))%p
    if x<=n+r and x%(p*p):break
  else:
   if not powerful5(n-1):print(n,'left');continue
   if not powerful5(n+1):print(n,'right');continue
   raise ValueError((c,B,n,l,r))
   continue
  print(n,p)
 assert not groups and checked==sum(count.values())==38535
 print('checked',checked)
for k in range(13,18):
 for a in range(1,49):
  n=prod(range(a,a+k));assert any(n%p==0 and n%(p*p) for p in ps[:20])
if __name__=='__main__':
 for f in sys.argv[1:]:check(f)
