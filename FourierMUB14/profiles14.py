"""Exact graph for the 1260 active rays in fourier14.md.
Run after the total and upper-bound verifiers. Standard Python 3, assertions on.
"""
from itertools import product
from math import gcd,isqrt
from collections import Counter
assert __debug__
p=1000000000000011529
def lucas(m,g,primes):
 assert pow(g,m-1,m)==1
 n=m-1
 for h in primes:
  assert n%h==0 and gcd(pow(g,(m-1)//h,m)-1,m)==1
  while not n%h:n//=h
 assert n==1
def small(m):
 assert m>=2 and all(m%d for d in range(2,isqrt(m)+1))
q0=57807504709
for m in (2,3,7,17,53,673,5227,17389):small(m)
lucas(q0,2,[2,3,53,5227,17389])
lucas(p,29,[2,3,7,17,673,q0])
assert 168**4*((14*7**2*14)**2+14**3)<p
def reductions():
 for a,U,B in [(51764118861699770,27194391840111606,230184883972935811),
               (-51764118861699770,222390775966805912,358904956889437773)]:
  for u,b,i,m in product((U,-U),(B,-B),(242542403583356886,-242542403583356886),range(1,7)):
   x=pow(489952871439368762,m,p)
   assert (a*a-21)%p==(u*u-42*(a-3))%p==(b*b-14*a+49)%p==(i*i+1)%p==0
   assert u*b%p and pow(x,7,p)==1 and x!=1
   yield a,u,b,i,x
def seeds(a,u,b,i,x):
 # A: chirp. B: difference-set vector. C: two-block vector.
 R=(1,2,4)
 s=(21+3*a-u)*pow(24,-1,p)%p;t=(21+3*a+u)*pow(24,-1,p)%p
 B=-t*b*pow(7,-1,p)%p;D=s*b*pow(7,-1,p)%p
 d=(sum(pow(x,r,p)for r in R)-1)*pow(2,-1,p)%p
 A=[];L=[];C=[]
 for j in range(14):
  v=j%7;w=-i if j%2 else 1
  A.append(w*pow(x,v*v,p)%p);L.append(w*(d if v in R else 1)%p)
  e=1 if v in R else -1
  C.append((w if not v else e*D+i*(t-1) if j%2 else 1-s+e*i*B)%p)
 return [A,L,C]
def evaluate(h):
 a,u,b,i,x=h
 w=-pow(x,4,p)%p
 om=[pow(w,k,p)for k in range(14)]
 Z=seeds(*h);C=seeds(a,u,b,-i,pow(x,-1,p))
 def fourier(r,dir):
  return [sum(om[dir*j*k%14]*r[k]for k in range(14))%p for j in range(14)]
 X=[]
 for r,s in zip(Z,C):
  f=fourier(r,1);g=fourier(s,-1)
  assert all(x*y%p==1 for x,y in zip(r,s)) and all(x*y%p==14 for x,y in zip(f,g))
  X.extend([(r,s,1),(s,r,1),(f,g,14),(g,f,14)])
 return Z,C,X,om
def image(data,label):
 _,_,X,om=data
 c,u,b,k=label;r,s,m=X[c]
 a=[om[k*j%14]*r[(b+u*j)%14]%p for j in range(14)]
 d=[om[-k*j%14]*s[(b+u*j)%14]%p for j in range(14)]
 return a,d,m
def dot(a,b):return sum(x*y for x,y in zip(a,b))%p
def test(z,w):
 a,b,m=z;c,d,n=w;f=dot(a,d);g=dot(b,c)
 if not f and not g:return 1
 if f*g%p==14*m*n:return 2
 return 0
def reps(d):
 Z,C,X,om=d
 seen={}
 for L in product(range(len(X)),(1,3,5,9,11,13),range(14),range(14)):
  r,s,m=image(d,L)
  inv=pow(r[0],-1,p)
  key=tuple(v*inv%p for v in r)
  if key in seen:assert seen[key][0]//4==L[0]//4
  else:seen[key]=L
 assert Counter(l[0]//4 for l in seen.values())=={0:84,1:392,2:784}
 return list(seen.values())
def profiles(O,M):
 # Select minimum unused vertex globally, extend its entire orthogonal
 # block, then process later blocks recursively on common MU-neighbours.
 coff=Counter()
 def blocks(Y,sizes):
  if len(sizes)>=2:coff[tuple(sorted(sizes,reverse=True))]+=1
  while Y:
   b=Y&-Y;Y^=b;i=b.bit_length()-1
   def extend(C,N,m):
    if not sizes and not N:return
    blocks(N,sizes+(m,))
    while C:
     c=C&-C;C^=c;j=c.bit_length()-1
     extend(C&O[j],N&M[j],m+1)
   extend(Y&O[i],Y&M[i],1)
 blocks((1<<len(O))-1,())
 return coff
def main():
 H=list(reductions())
 assert len(set(H))==96
 data=evaluate(H[0]);labels=reps(data)
 Z,C,_,_=data;Y=[image(data,l)for l in labels]
 good=[]
 for t in range(3):
  hits=Counter()
  for h,g in enumerate(Y):
   y=test((Z[t],C[t],1),g)
   if y:hits[y,labels[h][0]//4]+=1;good.append((t,h,y))
  print("seed",t,"(edge: 1 orthogonal, 2 MU; orbit) counts",sorted(hits.items()),flush=True)
  assert any(y==2 for y,z in hits)
 for h in H[1:]:
  d=evaluate(h);Z,C,_,_=d
  for t,k,y in good:assert test((Z[t],C[t],1),image(d,labels[k]))==y,(h,t,k,y)
 print("Verified seed incidences over all 96 reductions",flush=True)
 M=[0]*len(Y);O=M.copy()
 for i,r in enumerate(Y):
  for j in range(i):
   l=test(r,Y[j])
   if l:
    G=O if l==1 else M
    G[i]|=1<<j;G[j]|=1<<i
 print("degree census (orbit, orthogonal, MU)",sorted(Counter((l[0]//4,o.bit_count(),m.bit_count()) for l,o,m in zip(labels,O,M)).items()))
 coeff=profiles(O,M)
 print("Exact numbers, unordered blocks of rays",sorted(coeff.items()))
 assert max(map(sum,coeff))==7 and max(map(len,coeff))==3 and coeff[3,3,1]==3136
if __name__=="__main__":main()

