from math import prod,gcd,isqrt
from collections import Counter
def table(kmax):
 ps=[5,7,11,13]
 M=30030
 rules=set()
 for k in range(13,kmax+1):
  count=0
  for a in range(M):
   s=[1]*k
   for p in ps:
    r=(-a)%p
    if r+p<k:
     for i in range(r,k,p):s[i]*=p
   best=[i for i in range(1,k-1) if s[i-1]*s[i+1]==1]
   if any(s[i]==1 for i in best):continue
   count+=1
   def cost(i):
    m=(a+i)%6
    return (68 if m in [1,5] else 62 if m in [2,4] else 59 if m==3 else 53)+{5:12,7:14,11:17,13:19,35:26,55:29,65:30,77:31,91:32,143:36,385:43}.get(s[i],100)
   j=min(best,key=cost)
   for c in [1,2,3,6]:
    if (a+j)%c:continue
    for d in [5,7,11,13,35]:
     if s[j]%d:continue
     m=0 if (a+j)%2 else (1 if c%2==0 else 2)
     n=0 if (a+j)%3 else (1 if c%3==0 else 2)
     # Units 0.1 bit; rounded above, includes lower range with H < 44 log 2 separately
     B=([[671,585,421],[617,530,367],[513,427,264]][m][n]+{5:114,7:138,11:170,13:182,35:252}[d]+9)//10
     B=max(B,44)
     rules.add((c*d,B,(a+j)%M,j,k))
   assert s[j] in [5,7,11,13,35]
  print(k,count)
 print('records',len(rules),'max',max(r[1] for r in rules))
 print(Counter((c,B) for c,B,x,j,k in rules))
 return sorted(rules)
if __name__=='__main__':
 for r in [17]:
  a=table(r)
  with open('certificates/rules%d.txt'%r,'w') as f:
   for row in a:print(*row,file=f)
