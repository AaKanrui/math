#!/usr/bin/env python3
"""A trace bound in order seven: Python standard library, integer arithmetic.

Run: python3 -I verify_trace_seven.py
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from pathlib import Path
from random import Random
from math import gcd, isqrt
import json
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

V = tuple(range(7))
E = list(combinations(V, 2))
ED = [[0]*7 for i in V]
for k, (a,b) in enumerate(E):
    ED[a][b] = ED[b][a] = 1 << (3*k)
PERMS = tuple(permutations(V))


def graph_codes(caps):
    """Enumerate labelled dot monomials, with 3-bit edge multiplicities."""
    c = list(caps)
    assert all(0 <= x <= 4 for x in c)
    def visit(k,h):
        if k == 21:
            yield h
            return
        a,b = E[k]
        for v in range(min(c[a],c[b])+1):
            c[a] -= v
            c[b] -= v
            yield from visit(k+1, h+v*ED[a][b])
            c[a] += v
            c[b] += v
    yield from visit(0,0)


def unpack(h):
    return tuple((h >> (3*k)) & 7 for k in range(21))


def relabel(g,p):
    return sum(v*ED[p[i]][p[j]] for (i,j),v in zip(E,g) if v)


def orbit_table():
    label = {}
    reps, sizes = [], []
    for h in graph_codes([2]*7):
        if h in label:
            continue
        g = unpack(h)
        orb = {relabel(g,p) for p in PERMS}
        assert not any(x in label for x in orb)
        label.update(dict.fromkeys(orb, len(reps)))
        sizes.append(len(orb))
        reps.append(g)
    assert len(label) == 22054 and len(reps) == 45
    return label, reps, sizes


def atoms(order, marked):
    """Orbit sums for a subgroup preserving the last 'marked' labels."""
    group = [p for p in PERMS if all(p[i]>=7-marked for i in range(7-marked,7))]
    seen = set()
    a = []
    for w in combinations_with_replacement(V, order):
        c = [1-w.count(i) for i in V]
        if min(c)<0:
            continue
        for h in graph_codes(c):
            if (w,h) in seen:
                continue
            g = unpack(h)
            orb = {(tuple(sorted(p[i] for i in w)), relabel(g,p)) for p in group}
            a.append(sorted(orb))
            seen.update(orb)
    return a


@lru_cache(None)
def contraction(u,v):
    """Scaled inner product of symmetric trace-free tensors, orders 0 to 3."""
    assert len(u)==len(v)<=3
    d = len(u)
    f = Counter()
    for w in permutations(v):
        f[sum(ED[a][b] for a,b in zip(u,w))] += (1,1,3,5)[d]
    if d==2:
        f[ED[u[0]][u[1]]+ED[v[0]][v[1]]] -= 2
    if d==3:
        for i,j in product(range(3),repeat=2):
            k = ED[u[i-1]][u[i-2]]+ED[v[j-1]][v[j-2]]+ED[u[i]][v[j]]
            f[k] -= 2
    return [(k,c) for k,c in f.items() if c]


def positive(H):
    assert H and all(len(row)==len(H) and all(type(x)==int for x in row) for row in H)
    assert H==[list(col) for col in zip(*H)]
    while H:
        h=H[0][0]
        assert h>0
        H=[[h*H[i][j]-H[i][0]*H[0][j] for j in range(1,len(H))] for i in range(1,len(H))]


def block(B,ans):
    l,t=map(int,B['tag'])
    assert 0<=l<=3 and 0<=t<=2
    H,U=B['H'],B['U']
    positive(H)
    A=atoms(l,t)
    assert len(U)==len(A) and all(len(v)==len(H) for v in U)
    assert all(type(x)==int for v in U for x in v)
    for i,x in enumerate(U):
        z=[sum(u*v for u,v in zip(x,row)) for row in H]
        w,h=A[i][0]
        for j,y in enumerate(U[:i+1]):
            f=len(A[i])*(2 if i!=j else 1)*sum(u*v for u,v in zip(z,y))
            for w2,h2 in A[j]:
                for k,c in contraction(w,w2):
                    ans[LABEL[h+h2+k]]+=f*c


def match(U):
    if not U:
        yield 0,0
        return
    yield from match(U[1:])
    for j in range(1,len(U)):
        for h,k in match(U[1:j]+U[j+1:]):
            yield h+ED[U[0]][U[j]],k+1


def add_relations(R,ans):
    U=(0,1,2,3)
    for r,x,w in R:
        assert type(r)==type(w)==int and 1<=r<=4
        assert len(x)==21 and all(type(a)==int and a>=0 for a in x)
        W=tuple(range(r))+tuple(range(4,8-r))
        assert all((i in U)+(i in W)+sum(a for e,a in zip(E,x) if i in e)<=2 for i in V)
        h=relabel(x,V)
        for p in permutations(W):
            k=h+sum(ED[a][b] for a,b in zip(U,p))
            ans[LABEL[k]]+=w*(-1)**sum(a>b for a,b in combinations(p,2))


def main():
    global LABEL
    LABEL,rep,sizes=orbit_table()
    data=json.loads(Path(__file__).with_name('trace94.json').read_text())
    g,D=data['g'],data['scale']
    assert type(g)==type(D)==int and min(g,D)>0
    ans=[0]*len(rep)
    for b in data['blocks']:
        block(b,ans)
    add_relations(data['relations'],ans)
    # P=(8/3) per(A), J=(8/3) tr(F). Compute P(94P-25J).
    P={h:(840,280,56,8)[k] for h,k in match(V)}
    J=Counter()
    for i in V:
        for h,k in match(tuple(j for j in V if i!=j)):
            J[h]+=(210,70,14,2)[k]
    goal=[0]*len(rep)
    assert set(J)<=set(P)
    for h,a in P.items():
        for k,b in P.items():
            goal[LABEL[h+k]]+=a*(94*b-25*J[k])
    assert all(g*x==D*y for x,y in zip(ans,goal))
    print('PASS: 25 tr(F) <= 94 per(A) in order seven, complex rank <= 2')
    print('Positive definite blocks:',[len(b['H']) for b in data['blocks']])
    print('Exact polynomial identity:',len(rep),'orbits;',len(LABEL),'labelled monomials')


if __name__=='__main__':
    main()

