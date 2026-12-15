#!/usr/bin/env python3
"""Order-four eigenvalue certificate: integers only, Python standard library.

Run: python3 -I verify_four.py
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from pathlib import Path
from math import gcd
import json

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

V = tuple(range(4))
E = list(combinations(V, 2))
ED = [[0]*4 for i in V]
for k, (a,b) in enumerate(E):
    ED[a][b] = ED[b][a] = 1 << (3*k)
PERMS = tuple(permutations(V))


def graph_codes(caps):
    """Enumerate labelled dot monomials, with 3-bit edge multiplicities."""
    c = list(caps)
    assert all(0 <= x <= 4 for x in c)
    def visit(k,h):
        if k == 6:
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
    return tuple((h >> (3*k)) & 7 for k in range(6))


def relabel(g,p):
    return sum(v*ED[p[i]][p[j]] for (i,j),v in zip(E,g) if v)


def orbit_table():
    label = {}
    reps, sizes = [], []
    for h in graph_codes([4]*4):
        if h in label:
            continue
        g = unpack(h)
        orb = {relabel(g,p) for p in PERMS}
        assert not any(x in label for x in orb)
        label.update(dict.fromkeys(orb, len(reps)))
        sizes.append(len(orb))
        reps.append(g)
    assert len(label) == 641 and len(reps) == 61
    return label, reps, sizes


def atoms(order, marked):
    """Orbit sums for a subgroup preserving the last 'marked' labels."""
    group = [p for p in PERMS if all(p[i]>=4-marked for i in range(4-marked,4))]
    seen = set()
    a = []
    for w in combinations_with_replacement(V, order):
        c = [2-w.count(i) for i in V]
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
    """Scaled inner product of symmetric trace-free tensors, orders 0 to 2."""
    assert len(u)==len(v)<=2
    d = len(u)
    f = Counter()
    for w in permutations(v):
        f[sum(ED[a][b] for a,b in zip(u,w))] += (1,1,3)[d]
    if d==2:
        f[ED[u[0]][u[1]]+ED[v[0]][v[1]]] -= 2
    return [(k,c) for k,c in f.items() if c]


def gram_matrix(block):
    dim = len(block['columns'])
    vals = block['H']
    assert dim>0 and len(vals)==dim*(dim+1)//2
    assert all(type(x)==int for x in vals)
    H = [[0]*dim for _ in range(dim)]
    z = 0
    for i in range(dim):
        for j in range(i+1):
            H[i][j] = H[j][i] = vals[z]
            z += 1
    # Positive multiples of successive Schur complements.
    M=H
    while M:
        a=M[0][0]
        assert a>0
        M=[[a*x-r[0]*s for x,s in zip(r[1:],M[0][1:])] for r in M[1:]]
        if M:
            d=gcd(*(x for row in M for x in row))
            assert d>0
            M=[[x//d for x in row] for row in M]
    return H


def block_coeffs(block,out):
    order, marked = block['order'],block['marked']
    assert order in range(3) and marked in range(2)
    A = atoms(order, marked)
    H = gram_matrix(block)
    rows = [[] for _ in A]
    for j,col in enumerate(block['columns']):
        for i,v in col:
            assert type(i)==type(v)==int and 0<=i<len(A)
            rows[i].append((j,v))
    # In the full permutation average the left orbit may be replaced by
    # a single representative times its size. The right orbit is left intact.
    for a,r in enumerate(rows):
        if not r:
            continue
        u,h = A[a][0]
        y = [sum(row[j]*v for j,v in r) for row in H]
        for b in range(a+1):
            w = (1 if a==b else 2)*len(A[a])*sum(y[j]*v for j,v in rows[b])
            if not w:
                continue
            ct = {}
            for v,k in A[b]:
                t = h+k
                for m,c in contraction(u,v):
                    q = LABEL[t+m]
                    ct[q] = ct.get(q,0)+c
            for q,c in ct.items():
                out[q] += w*c
    return len(H)
def scalar_columns(block):
    assert block['order']==0
    A=atoms(0,block['marked'])
    for col in block['columns']:
        yield [(h,v) for i,v in col for w,h in A[i]]



def sign(s):
    return (-1)**sum(i>j for i,j in combinations(s,2))


def det_G():
    return [(sum(ED[i][j] for i,j in enumerate(s)),sign(s)) for s in PERMS]


def equalities(block):
    # The scalar feature columns q_1 and q_3 (zero-based).
    q=list(scalar_columns(block))
    m=Counter()
    for h,w in det_G():
        m[h]+=w
    for h,w in q[3]:
        m[h]-=2*w
    for i,j,k,l in ((0,1,2,3),(0,2,1,3),(0,3,1,2)):
        a,b=2*ED[i][j],2*ED[k][l]
        m[0]-=1; m[a]+=1; m[b]+=1; m[a+b]-=1
    assert not any(m.values())
    for positives,c in ((2,1),(3,9)):
        s=[1]*positives+[-1]*(3-positives)+[1]
        poly=Counter()
        for h,w in q[1]:
            d=0
            for (i,j),v in zip(E,unpack(h)):
                w*=(s[i]*s[j])**v
                if j==3:
                    d+=v
            poly[d]+=w
        poly[2]-=c
        poly[0]+=c
        assert not any(poly.values())


@lru_cache(None)
def match(S):
    if not S:
        return [(0,0)]
    out=match(S[1:]).copy()
    for k in range(1,len(S)):
        for h,v in match(S[1:k]+S[k+1:]):
            out.append((h+ED[S[0]][S[k]],v+1))
    return out


def matrix():
    """P=8 per(A); D=8 F. Pair (h,s) denotes g_h times i det(s) if s is nonempty."""
    P={(h,()):(60,20,4)[k] for h,k in match(V)}
    D={}
    for i in V:
        for j in V:
            U=tuple(a for a in V if a not in (i,j))
            if i==j:
                D[i,j]={(h,()):(24,8)[k]for h,k in match(U)}
                continue
            T=Counter()
            for h,k in match(U):
                for b in (0,ED[i][j]):
                    T[h+b,()]+=(12,4)[k]
            for a in U:
                trip=(i,j,a)
                for h,k in match(tuple(b for b in U if b!=a)):
                    coeff=4
                    T[h+ED[i][a],()]+=coeff
                    T[h+ED[j][a],()]+=coeff
                    T[h,tuple(sorted(trip))]+=sign(trip)*coeff
            D[i,j]=dict(T)
        assert P==add(*(D[i,j]for j in V))
    return P,D


def add(*polys):
    s=Counter()
    for p in polys:
        s.update(p)
    return {h:v for h,v in s.items()if v}


@lru_cache(None)
def volumes(a,b):
    if not a or not b:
        return [(0,a or b,1)]
    return [(sum(ED[i][j] for i,j in zip(a,t)),(),-sign(t)) for t in permutations(b)]


def multiply(A,B,scale=1):
    s=Counter()
    for (g,a),x in A.items():
        for (h,b),y in B.items():
            for f,v,w in volumes(a,b):
                s[g+h+f,v]+=scale*w*x*y
    return {h:v for h,v in s.items()if v}



def target():
    P,D=matrix()
    E=[{(0,()):1}]
    for k in range(1,4):
        terms=[]
        for rows in combinations(V,k):
            for perm in permutations(rows):
                f={(0,()):sign(perm)}
                for i,j in zip(rows,perm):
                    f=multiply(f,D[i,j])
                terms.append(f)
        E.append(add(*terms))
    out=Counter()
    for j,f in enumerate(E):
        for _ in range(4-j):
            f=multiply(f,P)
        for (h,t),v in f.items():
            if not t:
                out[LABEL[h]]+=v*(24,-18,12,-6)[j]
    return out


def main():
    cert=json.loads(Path(__file__).with_name('rank2_4.json').read_text())
    s=cert['scale']
    assert type(s)==int and s>0
    out=Counter()
    orders=[block_coeffs(block,out) for block in cert['blocks']]
    for g,c in cert['relations']:
        assert len(g)==6 and all(type(x)==int and 0<=x<=2 for x in g)
        assert type(c)==int
        h=relabel(g,V)
        for a,v in det_G():
            out[LABEL[h+a]]+=v*c
    lhs=target()
    assert all(out[i]==s*lhs[i] for i in set(lhs)|set(out))
    b=cert['blocks'][0]
    assert b['order']==b['marked']==0
    equalities(b)
    print("PASS n=4: 61 orbit means; positive definite blocks",orders,
          "; exact polynomial identity and equality tests.")


LABEL,_,_=orbit_table()
if __name__=='__main__':
    main()

