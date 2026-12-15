"""Independent cross-check: integer spinors, explicit permutation sums, no floating point."""
from itertools import permutations
from math import prod
from pathlib import Path
import random,runpy
lib=runpy.run_path(str(Path(__file__).with_name('verify_trace_six.py')))
V=tuple(range(6))
def cmul(a,b):
    x,y=a;u,v=b
    return x*u-y*v,x*v+y*u
def inner(r,s):
    a,b,c,d=r;x,y,z,w=s
    return a*x+b*y+c*z+d*w,a*y-b*x+c*w-d*z
def check(spinors):
    G=[[inner(x,y)for y in spinors]for x in spinors]
    norms=[G[i][i][0]for i in V]
    dist={(i,j):2*sum(t*t for t in G[i][j])-norms[i]*norms[j]for i in V for j in V if i<j}
    def paired(U):
        return sum(a*prod(dist[e]for e in m)*prod(norms[i]for i in U if all(i not in e for e in m))for m,a in lib['permanent_terms'](U))
    p=t=u=v=0
    for f in permutations(V):
        z=1,0
        for i,j in enumerate(f):z=cmul(z,G[i][j])
        fixed=sum(i==j for i,j in enumerate(f))
        p+=z[0];u+=z[1];t+=fixed*z[0];v+=fixed*z[1]
    trace=sum(norms[i]*paired(tuple(j for j in V if i!=j))for i in V)
    if u or v or 32*p!=paired(V) or 32*t!=trace or 18*p<5*t:raise ArithmeticError
    return p,t
if __name__=='__main__':
    rng=random.Random(314159)
    for i in range(20):
        check([tuple(rng.randint(-4,4) for _ in range(4)) for j in V])
    poles=[(1,0,0,0),(0,0,1,0),(1,0,1,0),(1,0,-1,0),(1,0,0,1),(1,0,0,-1)]
    if check(poles)!=(15*16,54*16):raise ArithmeticError
    print('PASS: 20 Gaussian-integer tests and octahedron via full permutation sums.')
