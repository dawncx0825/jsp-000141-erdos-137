from math import isqrt
from pathlib import Path
assert __debug__
def read(B):
 lines=Path(f'results/g{B}.txt').read_text().splitlines()
 rows=set()
 for line in lines:
  r,m,n=map(int,line.split())
  assert r in [2,3] and min(m,n)>=1 and m**5<=1<<B
  v=m**(5-r)*n**r
  x=isqrt(2*v-1)
  assert x*x+1==2*v and v<=1<<B and x%2==1
  rows.add(x)
 print('B, raw, distinct incl 1',B,len(lines),len(rows))
 return rows
