#!/usr/bin/env python3
"""Integer replay of tr(F) <= (18/5) per(A) for six complex spinors. Python 3 only."""
from collections import Counter
from itertools import combinations, permutations
from math import factorial

# CERTIFICATE: denominator, orbit-to-feature matrices U, lower triangles of H.
SCALE, BLOCKS = (1458594000000,
 [([[0, 1, 2], [1, 0, 1], [1, 0, 0], [0, 1, -1]],
   [23718760051284, 77359514161570, 252337568904440, 73028775211640, 238209021801972,
    224875924520530]),
  ([[0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1],
    [0, 0, 1, 1, -1, 0, 0]],
   [54603704644956, 8766138271248, 2436581277000, -12460821563970, -3164038989966,
    34748412079656, -76187780379522, -13859174766762, 42211341335718, 140927552375004,
    -75151237846392, -12696020792478, 63708705024228, 146580671815812, 175205723538012,
    82783539530334, 15260212999944, -43096532862438, -148390976587032, -153711816645888,
    156959923159638, -55210893258294, -8722594864566, 39708877305132, 109762580810511,
    122069365752906, -114202109371662, 90671235189300]),
  ([[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1], [1, -1, -1, 1, -1, 1]],
   [55019158706508, 13076566508484, 14378969228310, 7330475165109, 1326298065606,
    1008568158804, 653349469014, 215591861952, 94018052052, 16361048898, 35130187297020,
    -8782404252525, 5320007201682, 329870513961, 48484498900014, 120775958982, -6615976722246,
    254800727127, -38410614396, 10176269027004, 3923801642844])])

V = tuple(range(6))


def demand(condition, message):
    if not condition:
        raise ArithmeticError(message)


def positive_definite(values, d):
    """Symmetric positive pivots, fraction-free Schur complements."""
    demand(len(values) == d*(d+1)//2, "bad dimension")
    H = [[values[max(i,j)*(max(i,j)+1)//2+min(i,j)]
          for j in range(d)] for i in range(d)]
    A = H
    for _ in range(d):
        a = A[0][0]
        demand(a > 0, "nonpositive pivot")
        A = [[a*A[i][j]-A[i][0]*A[0][j] for j in range(1,len(A))]
             for i in range(1,len(A))]
    return H


def edges(*args):
    return tuple(sorted((min(i,j),max(i,j)) for i,j in args if i!=j))


def matchings(vertices):
    """All matchings, including the empty matching."""
    if not vertices:
        yield ()
        return
    x, rest = vertices[0], vertices[1:]
    yield from matchings(rest)
    for k, y in enumerate(rest):
        for residual in matchings(rest[:k]+rest[k+1:]):
            yield ((x,y),)+residual


def permanent_terms(vertices):
    """32 times the normalized rank-two Gram permanent, for n=5,6."""
    n = len(vertices)
    for m in matchings(vertices):
        numerator = 32*factorial(n+1)
        denominator = (1<<n)
        for j in range(len(m)):
            denominator *= 2*j+3
        demand(numerator % denominator == 0, "noninteger coefficient")
        yield m, numerator//denominator


def target():
    P = dict(permanent_terms(V))
    D = Counter()
    for vertex in V:
        for m, a in permanent_terms(tuple(i for i in V if i != vertex)):
            D[m] += a
    ans = Counter()
    for g, p in P.items():
        for h, r in P.items():
            ans[tuple(sorted(g+h))] += 6*SCALE*p*(18*r-5*D[h])
    return ans


def features(degree,k):
    """a = marked indices, m = matching on the unmarked indices, b = row in U."""
    for a in combinations(V,degree):
        for m in matchings(tuple(i for i in V if i not in a)):
            if degree == 0:
                b = len(m)
            elif k in a:
                b = 6-degree+len(m)
            else:
                b = 2*len(m)-int(any(k in e for e in m))
            yield a,m,b


def contraction(a,b):
    if not a:
        yield (),1
    elif len(a)==1:
        yield edges((a[0],b[0])),1
    else:
        i,j=a
        r,s=b
        yield edges((i,r),(j,s)),3
        yield edges((i,s),(j,r)),3
        yield edges((i,j),(r,s)),-2


def add_block(ans,degree,U,lower):
    n,d=len(U),len(U[0])
    demand(n == [4,8,7][degree] and all(len(u)==d for u in U), "bad block")
    H=positive_definite(lower,d)
    B=[[sum(U[i][a]*H[a][b]*U[j][b] for a in range(d) for b in range(d))
        for j in range(n)] for i in range(n)]
    for k in V:
        fs=list(features(degree,k))
        for i,(a,g,r) in enumerate(fs):
            for j,(b,h,s) in enumerate(fs[:i+1]):
                v=(2 if i!=j else 1)*B[r][s]
                for extra,f in contraction(a,b):
                    ans[tuple(sorted(g+h+extra))]+=17280*v*f


def add_relations(ans):
    def det(a,b):
        for p in permutations(range(4)):
            sign=(-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
            m=edges(*((a[i],b[p[i]]) for i in range(4)))
            ans[m] -= sign*36*17280*SCALE
    for a in combinations(V,4):
        det(a,a)
    for z in combinations(V,3):
        for i,j in combinations(tuple(k for k in V if k not in z),2):
            det(z+(i,),z+(j,))


def main():
    demand(SCALE>0 and len(BLOCKS)==3,"bad certificate")
    ans=Counter()
    for l,(U,h) in enumerate(BLOCKS):
        add_block(ans,l,U,h)
    add_relations(ans)
    ans.subtract(target())
    demand(all(c==0 for c in ans.values()),"labelled polynomial mismatch")
    print("PASS: sharp trace estimate for order 6, complex rank <=2")
    print("3 positive definite blocks (3,7,6); exact labelled identity:",len(ans),"monomials")


if __name__=="__main__":
    main()

