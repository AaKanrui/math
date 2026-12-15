#!/usr/bin/env python3
"""Check the seven-spinor Pauli expansion against direct permanent products.
These are regression tests, not a proof by sampling."""
from itertools import permutations, combinations
from math import prod
from pathlib import Path
from random import Random
import runpy

if not __debug__:
    raise RuntimeError('Enable assertions.')
driver=runpy.run_path(str(Path(__file__).with_name("verify_seven.py")))
P,D=driver['matrix']()
V=tuple(range(7))
E=tuple(combinations(V,2))


def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1])


def inner(r,s):
    a,b,c,d=r
    x,y,z,w=s
    return a*x+b*y+c*z+d*w,a*y-b*x+c*w-d*z


def bloch(r):
    a,b,c,d=r
    return (2*(a*c+b*d),2*(a*d-b*c),a*a+b*b-c*c-d*d)


def det(a,b,c):
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2])for i in range(3))


def check(u):
    A=[[inner(r,s) for s in u]for r in u]
    F={(i,j):[0,0]for i in V for j in V}
    for perm in permutations(V):
        w=(1,0)
        for i,j in enumerate(perm):
            w=mul(w,A[i][j])
        for i,j in enumerate(perm):
            F[i,j][0]+=w[0]
            F[i,j][1]+=w[1]
    p=sum(F[0,j][0]for j in V)
    r=[bloch(v)for v in u]
    norm=[A[i][i][0]for i in V]
    dot=[sum(a*b for a,b in zip(r[i],r[j]))for i,j in E]
    vol={t:det(*(r[i]for i in t))for t in combinations(V,3)}

    def evaluate(poly):
        z=[0,0]
        for (g,t),c in poly.items():
            used=set(t)
            if t:
                c*=vol[t]
            while g:
                b=g&-g
                e=(b.bit_length()-1)//3
                assert b==1<<(3*e)
                used.update(E[e])
                c*=dot[e]
                g^=b
            z[int(bool(t))]+=c*prod(norm[i]for i in V if i not in used)
        return z
    assert [3*w for w in evaluate(P)]==[8*p,0]
    for pair,M in D.items():
        assert [3*w for w in evaluate(M)]==[8*w for w in F[pair]]


if __name__=="__main__":
    rng=Random(420619)
    for _ in range(16):
        check([tuple(rng.randint(-5,5)for _ in range(4))for i in V])
    for i in range(1,7):
        check([(1,0,0,0)]*i+[(0,0,1,0)]*(7-i))
    print("PASS: p and every entry of F on 16 Gaussian-integer inputs and six signed cuts.")

