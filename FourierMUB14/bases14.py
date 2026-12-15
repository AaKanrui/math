"""All common third bases of the Fourier pair in order 14.
Standard Python 3.10+, run after exact14.py. Uses its same data and routines.
"""
from pathlib import Path
from collections import Counter
from exact14 import single,n,L,T,certify,check_orbit,conj,l1,sub,mul,dot,divide,powers
assert __debug__ and n==14 and T==10**14
def neg(v):return -v[0],-v[1]
def same(x,y):
 return all(l1(sub(mul(a,y[0]),mul(b,x[0])))*10**9<=T*T for a,b in zip(x,y))
def different(X,Y):
 return any(not any(same(x,y)for y in Y) for x in X)
def distinct(blocks):
 # Select a pairwise distinguishable collection.
 good=[]
 for X in blocks:
  if all(different(X,Y)for Y in good):good.append(X)
 return len(good)
def product(q):
 err=max(l1(sub(mul(q[j],q[7]),mul(single,q[(j+7)%n] if j%2==0 else neg(q[(j+7)%n]))))
         for j in range(n))
 if err*10**12<=L**2:return True
 assert err*10**6>L**2
 return False
def shift(q):return [q[j:]+q[:j]for j in range(n)]
def mod(q):
 return [[divide(mul(powers[(i*j)%n],v),L)for i,v in enumerate(q)]for j in range(n)]
def skew(q,u):
 return [conj(q[(7+u*j)%n] if j%2==0 else neg(q[(7+u*j)%n]))for j in range(n)]
def forced(q,prod):
 A=shift(q);B=mod(q)
 if prod:return distinct([A[::2],B[::2]])
 return distinct([A,B,A[::2]+shift(skew(q,-1))[::2],B[::2]+mod(skew(q,1))[::2]])
def cliques(v):
 N=len(v);adj=[0]*N
 for j,x in enumerate(v):
  a=list(map(conj,x))
  for k in range(j):
   if l1(dot(a,v[k]))*10**9<=T**2:
    adj[j]|=1<<k;adj[k]|=1<<j
 def rec(s,d):
  if d==1:return s.bit_count()
  c=0
  while s.bit_count()>=d:
   b=s&-s;s^=b
   c+=rec(s&adj[b.bit_length()-1],d-1)
  return c
 return rec((1<<N)-1,13)
def main():
 rows=[]
 for line in Path(__file__).with_name('cyclic14.txt').read_text().splitlines():
  t=list(map(int,line.split()));assert len(t)==26
  rows.append([single]+list(zip(t[::2],t[1::2])))
 rows.sort();keys=[q[1][0]*L**2 for q in rows]
 rays=[];reps=[];length=0
 for j,q in enumerate(rows):
  w,p=certify(q)
  a,I=check_orbit(j,q,w,p,rows,keys)
  length+=a
  if p:
   rays.extend(I);r=[divide(v,L//T)for v in q]
   prod=product(q);reps.append((r,prod,a,forced(r,prod)))
 assert len(rays)==78288 and length==8464344
 spin=sum(a*l for r,b,a,l in reps if b)//14
 assert spin==146
 print('Seven-dimensional third bases, lower bound',spin,flush=True)
 counts=Counter()
 for i,(q,prod,a,l)in enumerate(reps):
  y=list(map(conj,q))
  S=[v for v in rays if l1(dot(y,v))*10**9<=T**2]
  upper=cliques(S)
  lower=l*(spin if prod else 1)
  print(i,'product' if prod else 'mixed',a,len(S),lower,upper,flush=True)
  assert upper==lower
  counts[prod,upper]+=a
 assert sum(a*c for (b,c),a in counts.items())==14*43100
 print('Ray counts by (product, number of completions)',sorted(counts.items()))
 print('Common third bases: 43,100; product: 21,316; remaining: 21,784.')
if __name__=='__main__':main()
