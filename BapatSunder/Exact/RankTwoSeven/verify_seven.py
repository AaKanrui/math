#!/usr/bin/env python3
"""Independent driver for the seven-spinor proof (standard library + GMP helper).

Build verify_kernel.cpp first. Run: python3 -I verify_seven.py
"""
from itertools import combinations, combinations_with_replacement, permutations
from math import gcd
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json, sys, subprocess, tempfile

if not __debug__:
    raise RuntimeError("Enable assertions.")
if hasattr(sys, 'set_int_max_str_digits'):
    sys.set_int_max_str_digits(100000)

V = tuple(range(7))
Triples = tuple(combinations(V, 3))
dot = [[0]*7 for x in V]
for k,(i,j) in enumerate(combinations(V,2)):
    dot[i][j]=dot[j][i]=1<<(3*k)


def sign(s):
    return (-1)**sum(i>j for i,j in combinations(s,2))


@lru_cache(None)
def match(S):
    if not S:
        return [(0,0)]
    out=match(S[1:]).copy()
    for k in range(1,len(S)):
        for h,v in match(S[1:k]+S[k+1:]):
            out.append((h+dot[S[0]][S[k]],v+1))
    return out


def matrix():
    """P=8 per(A)/3; D=8 F/3. Pair (h,s) denotes g_h times i det(s) if s is nonempty."""
    P={(h,()):(840,280,56,8)[k] for h,k in match(V)}
    D={}
    for i in V:
        for j in V:
            U=tuple(a for a in V if a not in (i,j))
            if i==j:
                D[i,j]={(h,()):(210,70,14,2)[k]for h,k in match(U)}
                continue
            T=Counter()
            for h,k in match(U):
                for b in (0,dot[i][j]):
                    T[h+b,()]+=(105,35,7)[k]
            for a in U:
                trip=(i,j,a)
                for h,k in match(tuple(b for b in U if b!=a)):
                    coeff=(35,7,1)[k]
                    T[h+dot[i][a],()]+=coeff
                    T[h+dot[j][a],()]+=coeff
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
    return [(sum(dot[i][j] for i,j in zip(a,t)),(),-sign(t)) for t in permutations(b)]


def multiply(A,B,scale=1):
    s=Counter()
    for (g,a),x in A.items():
        for (h,b),y in B.items():
            for f,v,w in volumes(a,b):
                s[g+h+f,v]+=scale*w*x*y
    return {h:v for h,v in s.items()if v}


def reduce_product(A, fixed):
    """The other factor is invariant when labels in fixed are fixed pointwise.
    Under the outer average, each orbit of the first factor can be merged.
    The sign records orientation of a scalar triple product.
    """
    E=tuple(combinations(V,2))
    free=[i for i in V if i not in fixed]
    group=[]
    for image in permutations(free):
        p=list(V)
        for i,j in zip(free,image):
            p[i]=j
        group.append((p,[dot[p[i]][p[j]]for i,j in E]))
    out={};seen=set()
    for g,a in A:
        if (g,a) in seen:
            continue
        edges=[(j,(g>>(3*j))&7)for j in range(21)if (g>>(3*j))&7]
        orbit={};zero=False
        for p,pm in group:
            t=tuple(p[i]for i in a)
            h=sum(u*pm[j]for j,u in edges)
            pair=(h,tuple(sorted(t)))
            if pair not in A:
                continue
            sg=sign(t)
            if pair in orbit and orbit[pair]!=sg:
                zero=True
            orbit[pair]=sg
        seen.update(orbit)
        if not zero:
            val=sum(sg*A[pair]for pair,sg in orbit.items())
            if val:
                out[g,a]=val
    return out


def quartic(f):
    P,D=matrix()
    def minor(i,j,k,l):
        return add(multiply(D[i,k],D[j,l]),multiply(D[i,l],D[j,k],-1))
    # Each product is averaged over all label permutations. These are
    # the terms in 97 E0 - 77 E1 + 57 E2 - 37 E3 + 17 E4 for full F/p,
    # after multiplication by P^4.
    S=multiply(P,P)
    B=minor(0,1,0,1)
    pairs=[
        (97,S,S),
        (-77*7,S,multiply(D[0,0],P)),
        (57*21,S,B),
        (-37*35,multiply(D[0,0],P),minor(1,2,1,2)),
        (37*70,multiply(D[0,1],P),minor(1,2,0,2)),
        (17*35,B,minor(2,3,2,3)),
        (-17*140,minor(0,1,0,2),minor(2,3,1,3)),
        (17*35,minor(0,1,2,3),minor(2,3,0,1)),
    ]
    # Only the labels of the right minor need to be fixed.
    fixed=[(),(0,),(0,1),(1,2),(0,1,2),(2,3),(1,2,3),(0,1,2,3)]
    pairs=[(c,reduce_product(a,h),b)for (c,a,b),h in zip(pairs,fixed)]
    bound=sum(6*abs(c)*sum(map(abs,a.values()))*sum(map(abs,b.values()))for c,a,b in pairs)
    assert bound<2**126
    print(len(pairs),file=f)
    for c,a,b in pairs:
        print(c,file=f)
        for u in (a,b):
            print(len(u),file=f)
            for (g,t),w in u.items():
                print(g,Triples.index(t) if t else -1,w,file=f)


def ints(A):
    return all(type(x)==int for x in A)


def verify_block(B,den,f):
    l,t=B["order"],B["marked"]
    assert type(l)==type(t)==int
    cols=B["columns"]
    k=len(cols);size=k*(k+1)//2
    assert 0<k<512
    base=B["base"]
    assert len(base)==size and ints(base)
    plus=[0]*size
    for a,b in B["plus"]:
        assert ints((a,b)) and 0<=a<size and not plus[a]
        plus[a]=b
    W=B["congruence"]
    assert len(W)==k and all(len(r)==k and ints(r)for r in W)
    F=[[0]*k for _ in range(k)];R=[[0]*k for _ in range(k)]
    cur=0
    for i in range(k):
        for j in range(i+1):
            F[i][j]=F[j][i]=base[cur]
            R[i][j]=R[j][i]=(abs(plus[cur])+den-1)//den
            cur+=1
    # Certify the dominant part W F W^t. R bounds the entrywise
    # absolute correction to F. A strict row-wise surplus implies PD.
    h=[sum(map(abs,r))for r in zip(*W)]
    q=[sum(x*y for x,y in zip(r,h))for r in R]
    def surplus(F,q):
        for i,v in enumerate(W):
            z=[sum(a*b for a,b in zip(v,row))for row in F]
            s=[sum(a*b for a,b in zip(z,r))for r in W]
            if 2*s[i]-sum(map(abs,s))<=sum(abs(a)*b for a,b in zip(v,q)):
                return False
        return True
    if not surplus(F,q):
        cur=0
        for i in range(k):
            for j in range(i+1):
                F[i][j]=F[j][i]=den*base[cur]+plus[cur]
                cur+=1
        assert surplus(F,[0]*k)
    print(l,t,k,file=f)
    for v in cols:
        print(len(v),file=f)
        for i,b in v:
            assert ints((i,b))
            print(i,b,file=f)
    for a,b in zip(base,plus):
        print(a,b,file=f)
    print("Positive definite block",l,t,k,flush=True)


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


@lru_cache(None)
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


def gram_relations(cap):
    """Generate identically zero symmetric dot polynomials using det(G[U,W])."""
    U = (0,1,2,3)
    for k in (1,2,3,4):
        W = tuple(range(k))+tuple(range(4,8-k))
        extra = []
        for y in permutations(W):
            sg = (-1)**sum(a>b for a,b in combinations(y,2))
            extra.append((sum(ED[i][j] for i,j in zip(U,y)), sg))
        UW = {frozenset(U), frozenset(W)}
        stabilizer = [p for p in PERMS if
                      {frozenset(p[x] for x in s) for s in UW} == UW]
        seen = set()
        for h in graph_codes([cap-(i in U)-(i in W) for i in V]):
            if h in seen:
                continue
            g = unpack(h)
            seen.update(relabel(g,p) for p in stabilizer)
            row = Counter()
            for a,s in extra:
                row[LABEL[h+a]] += s
            yield {i:v for i,v in row.items() if v}


@lru_cache(None)
def atoms(order, marked):
    """Orbit sums for a subgroup preserving the last 'marked' labels."""
    group = [p for p in PERMS if all(p[i]>=7-marked for i in range(7-marked,7))]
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


def reduce_rows(rows):
    """Exact rational span via fraction-free elimination on short integer rows."""
    pivots = {}
    for row in rows:
        x=list(row)
        for i in range(len(x)):
            if not x[i]:
                continue
            if i not in pivots:
                pivots[i]=x
                break
            y=pivots[i]
            x=[y[i]*a-x[i]*b for a,b in zip(x,y)]
            f=gcd(*x)
            if f>1:
                x=[a//f for a in x]
    return len(pivots)


def scalar_columns(block):
    assert block['order']==0
    A=atoms(0,block['marked'])
    for col in block['columns']:
        yield [(h,v) for i,v in col for w,h in A[i]]


def equality_check(blocks):
    global LABEL
    LABEL,_,_=orbit_table()
    # If Q=0, every feature at every permutation vanishes. First force five
    # directions to be on the same unoriented line using three-edge matchings.
    b0=next(b for b in blocks if (b['order'],b['marked'])==(0,0))
    b1=next(b for b in blocks if (b['order'],b['marked'])==(0,1))
    keys=[LABEL[atom[0][1]] for atom in atoms(0,0)]
    assert len(keys)==len(set(keys))==45
    def vector(c):
        assert not (set(c)-set(keys))
        return [c.get(i,0) for i in keys]
    rows=[vector(row) for row in gram_relations(2)]
    for poly in scalar_columns(b0):
        c=Counter()
        for h,v in poly:
            c[LABEL[h]]+=v
        rows.append(vector(c))
    def matchings(X):
        if not X:
            yield ()
            return
        for j in range(1,len(X)):
            for r in matchings(X[1:j]+X[j+1:]):
                yield (ED[X[0]][X[j]],)+r
    m=Counter()
    for pairs in [m for j in V for m in matchings(V[:j]+V[j+1:])]:
        for k in range(4):
            for chosen in combinations(pairs,k):
                m[LABEL[2*sum(chosen)]]+=(-1)**k
    assert reduce_rows(rows)==reduce_rows(rows+[vector(m)])
    print('Three-edge matching obstruction: PASS',flush=True)

    # Put the first five points at +/-e. For u,v the last points, set
    # X=e.u, Y=e.v, Z=u.v; work over the unrestricted ring Z[X,Y,Z].
    mon=[(i,j,k) for k in range(3) for i in range(3-k) for j in range(3-k)]
    for a in (3,4,5):
        rows=[]
        for block in (b0,b1):
            for marked in (sorted({0,a,5,6}) if block is b1 else [6]):
                p=[i for i in V if i!=marked]+[marked]
                def substitute(h):
                    s=x=y=z=0
                    for (i,j),w in zip(E,unpack(h)):
                        l,r=sorted((p[i],p[j]))
                        s+=w*((a<=l<5)+(a<=r<5))
                        if l==5:
                            z+=w
                        elif r==5:
                            x+=w
                        elif r==6:
                            y+=w
                    return mon.index((x,y,z)),(-1)**s
                mapped={h:substitute(h) for h in LABEL}
                for poly in scalar_columns(block):
                    row=[0]*len(mon)
                    for h,w in poly:
                        j,sg=mapped[h]
                        row[j]+=w*sg
                    rows.append(row)
        a1={(2,2,0):1,(1,1,1):-2,(0,0,2):1}
        if a==5:
            a2={(0,0,0):6,(1,1,1):25,(0,0,2):-31}
        else:
            a2={(0,0,0):1,(1,1,1):-4,(0,0,2):3}
        extra=[[u.get(t,0) for t in mon] for u in (a1,a2)]
        assert reduce_rows(rows)==reduce_rows(rows+extra)
        print('Five parallel/antipodal points, positive signs:',a,'PASS',flush=True)




def main():
    folder=Path(__file__).resolve().parent
    data=json.loads((folder/"rank2_7.json").read_text())
    den,scale=data["den"],data["scale"]
    assert ints((den,scale)) and min(den,scale)>0
    with tempfile.TemporaryFile(mode="w+") as f:
        quartic(f)
        print(den,scale,len(data["blocks"]),file=f)
        for B in data["blocks"]:
            verify_block(B,den,f)
        equality_check(data['blocks'])
        f.flush()
        f.seek(0)
        subprocess.run([str(folder/"verify_kernel")],stdin=f,check=True)
    print("PASS: 20 R4 - 3 e4 >= 0")


if __name__=="__main__":
    main()

