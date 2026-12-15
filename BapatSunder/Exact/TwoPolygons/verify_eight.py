#!/usr/bin/env python3
"""Exact order-eight witness; direct integer sums, no linear algebra libraries.
Also check the scalar steps used for the family of every order n >= 9.
Run: python3 -I verify_eight.py
"""
from fractions import Fraction as Q
from itertools import permutations
from math import factorial,comb
if not __debug__:
    raise RuntimeError("Enable assertions.")


def mul(a,b):
    return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]


def conj(a):
    return a[0],-a[1]


def dot(u,v):
    a,b=mul(conj(u[1]),v[1])
    return u[0]*v[0]+a,b


def witness():
    # Columns (real first coordinate, Gaussian-integer second coordinate).
    u=[(2,(1,0)),(2,(-1,0)),(2,(0,1)),(2,(0,-1)),
       (1,(1,1)),(1,(1,-1)),(1,(-1,1)),(1,(-1,-1))]
    w=[(2*x//a,-2*y//a) for a,(x,y) in u]
    # The first two columns have nonzero determinant, so rank is exactly two.
    assert u[0][0]*u[1][1][0]!=u[1][0]*u[0][1][0]
    n=len(u)
    A=[[dot(x,y) for y in u]for x in u]
    F=[[[0,0]for _ in u]for _ in u]
    for perm in permutations(range(n)):
        z=(1,0)
        for i,j in enumerate(perm):
            z=mul(z,A[i][j])
        for i,j in enumerate(perm):
            F[i][j][0]+=z[0]
            F[i][j][1]+=z[1]
    p=sum(z[0]for z in F[0])
    assert all([sum(v)for v in zip(*row)]==[p,0]for row in F)
    assert all(conj(F[i][j])==tuple(F[j][i]) for i in range(n) for j in range(n))
    norm=sum(x*x+y*y for x,y in w)
    rr=ii=0
    for i in range(n):
        for j in range(n):
            r,t=mul(mul(conj(w[i]),F[i][j]),w[j])
            rr+=r
            ii+=t
    assert (p,norm,rr,ii)==(13253184,36,482574336,0)
    assert rr>norm*p
    print('Gaussian integers: p =',p,'; norm^2 =',norm,'; w*Fw =',rr)
    print('Strict gap:',rr-norm*p,'; ratio:',Q(rr,norm*p))
    # Undo the column scaling and compare to the short analytic calculation.
    a,b=Q(1,4),Q(2)
    P=factorial(8)*(1+(a*b)**4+(b*b-a*a)**2/comb(8,4))
    assert Q(p,256)==P==Q(207081,4)<factorial(8)*Q(9,7)==51840


def check_family():
    # The proof for all n >= 9 is by inequalities, not a finite cutoff.
    # (n-2)^2 < n(n-3) as the difference is n-4;
    # (n-8)/(4(n-1)) >= 1/32 as 8(n-8)-(n-1)=7(n-9).
    assert Q(8,27)<Q(1,3)
    assert (Q(7,3)**4+1)/4**5<Q(1,32)
    assert Q(8,7)**4/4<1
    # Regression only: verify the dotted-line arithmetic on n=9,...,100.
    for n in range(9,101):
        m=n-4
        a,b=Q(1,4),Q(n-2,3)
        C=comb(n,4)
        T=m*a+4*b
        h=Q(n-2,3*(n-1))
        assert b**4/C<h
        assert a**m*(b**4+Q(1,C))<Q(1,32)
        assert T/(n-1)-1-h==Q(n-8,4*(n-1))>=Q(1,32)
    print('PASS: exact witness at n=8 and scalar cross-checks for the two-polygon family.')


if __name__=='__main__':
    witness()
    check_family()

