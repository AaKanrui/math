"""Cyclic-14 certificate. Standard Python >=3.10; assertions required.
Default verification reads cyclic14.txt. Option --refine FILE prepares proposed
integer centres from floating-point guesses; this is not itself verification.
"""
from bisect import bisect_left,bisect_right
from collections import Counter
from pathlib import Path
import sys
assert __debug__
n=14;L=10**40;R=10**15;T=10**14
single=(L,0)
def conj(x):return x[0],-x[1]
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sub(x,y):return x[0]-y[0],x[1]-y[1]
def mul(x,y):
 a,b=x;c,d=y
 return a*c-b*d,a*d+b*c
def dot(x,y):
 r=s=0
 for (a,b),(c,d) in zip(x,y):
  r+=a*c-b*d;s+=a*d+b*c
 return r,s
def l1(x):return abs(x[0])+abs(x[1])
def sq(x):return x[0]*x[0]+x[1]*x[1]
def rnd(x,b):return (2*x+b)//(2*b)
def divide(z,b):return rnd(z[0],b),rnd(z[1],b)
def inv(x):return divide(mul(conj(x),(L*L,0)),sq(x))
def total(x):return sum(i for i,j in x),sum(j for i,j in x)

# Primitive 14th root, error checked via the polynomial t^7 + 1.
t=(9009688679024191262361023195074450511659,4338837391175581204757683328483587546100)
v=(1,0);powers=[]
for j in range(14):
 if j==7:assert l1(add(v,(L**7,0)))*10**38<L**7
 powers.append(divide(mul(v,single),L**j))
 v=mul(v,t)
assert t[0]>0 and all(l1(z)<2*L for z in powers)
DFT=[[powers[(i*j)%n] for i in range(n)]for j in range(n)]
DFTc=[list(map(conj,row))for row in DFT]

def data(q):
 w=list(map(inv,q));f=[];J=[]
 for k in range(1,n):
  a=[mul(q[(i+k)%n],w[i]) for i in range(n)]
  f.append(total(a))
  J.append([sub(a[(i-k)%n],a[i]) for i in range(1,n)])
 return w,f,J
def proposal(J):
 # Floating point only proposes an inverse. Exact checks below.
 A=[[complex(a/L**2,b/L**2)for a,b in row]+[int(i==j)for j in range(n-1)]
        for i,row in enumerate(J)]
 for i in range(n-1):
  k=max(range(i,n-1),key=lambda k:abs(A[k][i])); A[k],A[i]=A[i],A[k]
  p=A[i][i]; A[i]=[x/p for x in A[i]]
  for j in range(n-1):
   if i!=j:
    t=A[j][i];A[j]=[x-t*y for x,y in zip(A[j],A[i])]
 return [[(round(z.real*R),round(z.imag*R))for z in row[n-1:]]for row in A]
def certify(q):
 assert len(q)==n and q[0]==single
 w,f,J=data(q)
 X=sum(map(l1,q));Y=sum(map(l1,w))
 assert X<=10**5*L and Y<=10**5*L and X*Y<=10**9*L**2
 assert max(map(l1,f))*10**31<=L**2
 B=proposal(J)
 assert max(sum(map(l1,row)) for row in B)<=10**5*R
 cols=list(zip(*J))
 for i,row in enumerate(B):
  a=[dot(row,c)for c in cols]
  a[i]=sub(a[i],(R*L**2,0))
  assert 100*sum(map(l1,a))<=R*L**2
 g=max(abs(sq(x)-L**2)for x in q)
 if g*10**28<=L**2:
  assert X<=30*L and Y<=30*L
  return w,True
 assert g*10000>L**2
 return w,False
def refine(name):
 for line in Path(name).read_text().splitlines():
  v=[round(float(x)*L)for x in line.split()]
  q=[single]+list(zip(v[2::2],v[3::2]))
  for _ in range(5):
   w,f,J=data(q)
   if max(map(l1,f))*10**33<=L**2:break
   B=proposal(J)
   for i,row in enumerate(B,1):
    q[i]=sub(q[i],divide(mul(q[i],dot(row,f)),R*L**2))
  certify(q)
  print(*(z for c in q[1:]for z in c))

def orbit(q,w):
 h=[divide(dot(q,r),L)for r in DFT]
 g=[divide(dot(w,r),n*L)for r in DFTc]
 for a,b in [(q,w),(w,q),(h,g),(g,h)]:
  for j in [False,True]:
   if j:a,b=list(map(conj,a)),list(map(conj,b))
   for u in (1,3,5,9,11,13):
    for i in range(n):
     yield a,b[i],i,u

def check_orbit(index,q,w,isphysical,rows,keys):
 hits=0;images={};D=L**3;slack=D//10**9
 for a,b,i,u in orbit(q,w):
  x,y=mul(a[(i+u)%n],b)
  for k,(c,d) in enumerate(powers):
   z=x*c-y*d
   lo=bisect_left(keys,z-slack)
   if not isphysical and (lo==len(keys) or keys[lo]>z+slack):continue
   coords=[mul(mul(a[(i+u*j)%n],b),powers[(k*j)%n])for j in range(1,n)]
   for t0 in range(lo,bisect_right(keys,z+slack,lo)):
    if all(l1((a1-a2*L**2,b1-b2*L**2))<=slack for (a1,b1),(a2,b2) in zip(coords,rows[t0][1:])):
     assert t0==index,(index,t0)
     hits+=1
   if isphysical:
    key=[]
    for z0 in coords:
     for v0 in z0:
      digit=rnd(v0*10**5,D)
      assert 2*abs(v0*10**5-digit*D)*10**10<(10**10-1)*D
      key.append(digit)
    key=tuple(key)
    if key not in images:
     images[key]=[(T,0)]+[divide(z0,D//T)for z0 in coords]
 assert hits>0 and 9408%hits==0
 amount=9408//hits
 if isphysical:assert len(images)==amount
 return amount,images.values()
def constellations(P):
 # Symmetric candidate-edge masks on orbits with an MU neighbour.
 n=len(P)
 O=[0]*n;M=[0]*n
 for i in range(n):
  y=list(map(conj,P[i]))
  for j in range(i):
   z=dot(y,P[j])
   if l1(z)*10**9<=T**2:
    O[i]|=1<<j;O[j]|=1<<i
   if abs(sq(z)-14*T**4)*10**9<=T**4:
    M[i]|=1<<j;M[j]|=1<<i
 counts=Counter()
 def visit(S,Y,sizes):
  # S: extend last orthogonal set. Y: open another MU set.
  if len(sizes)>1:
   assert sum(sizes)<=7 and len(sizes)<=3
   counts[tuple(sorted(sizes,reverse=True))]+=1
  elif not Y:return
  while S:
   b=S&-S;S^=b;v=b.bit_length()-1
   visit(S&O[v],Y&M[v],sizes[:-1]+(sizes[-1]+1,))
  while Y:
   b=Y&-Y;Y^=b;v=b.bit_length()-1
   visit(Y&O[v],Y&M[v],sizes+(1,))
 visit(0,(1<<n)-1,())
 print("Candidate constellations by decreasing block sizes:",sorted(counts.items()),flush=True)
def graph(reps,physical):
 tests=[];active=[]
 for q,lo,hi in reps:
  y=list(map(conj,q))
  S=[u for u in physical if abs(sq(dot(y,u))-14*T**4)*10**9<=T**4]
  if not S:continue
  active.extend(physical[lo:hi])
  deg=[]
  for u in S:
   r=list(map(conj,u))
   deg.append(sum(l1(dot(r,v))*10**9<=T**2 for v in S))
  tests.append((len(S),max(deg)))
  assert max(deg)<13,tests
 print("Nonempty candidate MU neighborhoods (size, max orthogonality degree):",sorted(tests),flush=True)
 print("Active rays:",len(active),flush=True)
 constellations(active)
def verify(name):
 rows=[]
 for line in Path(name).read_text().splitlines():
  v=list(map(int,line.split()))
  assert len(v)==26
  rows.append([single]+list(zip(v[::2],v[1::2])))
 rows.sort();keys=[q[1][0]*L**2 for q in rows]
 count=Counter();real=Counter();reps=[];physical=[]
 for j,q in enumerate(rows):
  w,p=certify(q)
  a,I=check_orbit(j,q,w,p,rows,keys)
  count[a]+=1
  if p:
   lo=len(physical)
   real[a]+=1;physical.extend(I);reps.append(([divide(z,L//T)for z in q],lo,len(physical)))
 length=sum(k*v for k,v in count.items())
 print("Certified lower bound:",length,"in",len(rows),"orbits",sorted(count.items()),flush=True)
 print("Physical image count:",len(physical),"in",len(reps),"orbits",sorted(real.items()),flush=True)
 assert length==8464344
 graph(reps,physical)
 print("Complete: 8,464,344 distinct simple roots; four MUBs containing I,F14 excluded.")
if __name__=="__main__":
 if len(sys.argv)>1 and sys.argv[1]=="--refine":refine(sys.argv[2])
 else:verify(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name("cyclic14.txt"))

