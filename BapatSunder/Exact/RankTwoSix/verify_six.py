#!/usr/bin/env python3
"""Order-six eigenvalue certificate: integers only, Python standard library.

Run: python3 -I verify_six.py
The matching trace estimate has its own separate short polynomial certificate.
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

V = tuple(range(6))
E = list(combinations(V, 2))
ED = [[0]*6 for i in V]
for k, (a,b) in enumerate(E):
    ED[a][b] = ED[b][a] = 1 << (3*k)
PERMS = tuple(permutations(V))


def graph_codes(caps):
    """Enumerate labelled dot monomials, with 3-bit edge multiplicities."""
    c = list(caps)
    assert all(0 <= x <= 4 for x in c)
    def visit(k,h):
        if k == 15:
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
    return tuple((h >> (3*k)) & 7 for k in range(15))


def relabel(g,p):
    return sum(v*ED[p[i]][p[j]] for (i,j),v in zip(E,g) if v)


def orbit_table():
    label = {}
    reps, sizes = [], []
    for h in graph_codes([4]*6):
        if h in label:
            continue
        g = unpack(h)
        orb = {relabel(g,p) for p in PERMS}
        assert not any(x in label for x in orb)
        label.update(dict.fromkeys(orb, len(reps)))
        sizes.append(len(orb))
        reps.append(g)
    assert len(label) == 478711 and len(reps) == 1228
    return label, reps, sizes


def gram_relations(cap):
    """Generate identically zero symmetric dot polynomials using det(G[U,W])."""
    U = (0,1,2,3)
    for k in (2,3,4):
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


def atoms(order, marked):
    """Orbit sums for a subgroup preserving the last 'marked' labels."""
    group = [p for p in PERMS if all(p[i]>=6-marked for i in range(6-marked,6))]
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


def gram_matrix(block,den):
    dim = len(block['columns'])
    vals = block['base']
    assert dim>0 and len(vals)==dim*(dim+1)//2
    assert all(type(x)==int for x in vals)
    h = [den*x for x in vals]
    for j,v in block['plus']:
        assert type(j)==type(v)==int and 0<=j<len(h)
        h[j] += v
    H = [[0]*dim for _ in range(dim)]
    z = 0
    for i in range(dim):
        for j in range(i+1):
            H[i][j] = H[j][i] = h[z]
            z += 1
    W = block['congruence']
    assert len(W)==dim and all(len(t)==dim and all(type(v)==int for v in t) for t in W)
    WH = [[sum(u*v for u,v in zip(a,b) if u) for b in H] for a in W]
    M = [[sum(u*v for u,v in zip(a,b) if v) for b in W] for a in WH]
    assert all(2*row[i]>sum(map(abs,row)) for i,row in enumerate(M))
    return H


def block_coeffs(block,den,out):
    order, marked = block['order'],block['marked']
    assert order in range(4) and marked in range(3)
    A = atoms(order, marked)
    H = gram_matrix(block,den)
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
    # If Q=0, every feature at every permutation vanishes. First force four
    # directions to be on the same unoriented line using perfect matchings.
    b0=next(b for b in blocks if (b['order'],b['marked'])==(0,0))
    b1=next(b for b in blocks if (b['order'],b['marked'])==(0,1))
    keys=[LABEL[atom[0][1]] for atom in atoms(0,0)]
    assert len(keys)==len(set(keys))==29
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
    for pairs in matchings(V):
        for k in range(4):
            for chosen in combinations(pairs,k):
                m[LABEL[2*sum(chosen)]]+=(-1)**k
    assert reduce_rows(rows)==reduce_rows(rows+[vector(m)])
    print('Perfect matching obstruction: PASS',flush=True)

    # Put the first four points at +/-e. For u,v the last points, set
    # X=e.u, Y=e.v, Z=u.v; work over the unrestricted ring Z[X,Y,Z].
    mon=[(i,j,k) for k in range(3) for i in range(3-k) for j in range(3-k)]
    for a in (2,3,4):
        rows=[]
        for block in (b0,b1):
            for marked in (range(6) if block is b1 else [5]):
                p=[i for i in V if i!=marked]+[marked]
                def substitute(h):
                    s=x=y=z=0
                    for (i,j),w in zip(E,unpack(h)):
                        l,r=sorted((p[i],p[j]))
                        s+=w*((a<=l<4)+(a<=r<4))
                        if l==4:
                            z+=w
                        elif r==4:
                            x+=w
                        elif r==5:
                            y+=w
                    return mon.index((x,y,z)),(-1)**s
                mapped={h:substitute(h) for h in graph_codes([2]*6)}
                for poly in scalar_columns(block):
                    row=[0]*len(mon)
                    for h,w in poly:
                        j,sg=mapped[h]
                        row[j]+=w*sg
                    rows.append(row)
        a1={(2,2,0):1,(1,1,1):-2,(0,0,2):1}
        if a==4:
            a2={(0,0,0):5,(1,1,1):16,(0,0,2):-21}
        else:
            a2={(0,0,0):1,(1,1,1):-4,(0,0,2):3}
        extra=[[u.get(t,0) for t in mon] for u in (a1,a2)]
        assert reduce_rows(rows)==reduce_rows(rows+extra)
        print('Four parallel/antipodal points, positive signs:',a,'PASS',flush=True)


class Rank:
    """Elimination modulo 8191, on rows packed in 32-bit lanes."""
    p = 8191
    assert all(8191%i for i in range(2,isqrt(8191)+1))
    def __init__(self,n):
        self.piv = {}
        self.n = n
        step = ((1<<(32*n))-1)//((1<<32)-1)
        self.low = step*8191
        self.high = step*16383

    def fold(self,x):
        # Each lane a+u*b was formed from a,b<2p and 0<=u<p, so is <2^27.
        # Two uses of 2^13 = 1 mod p put each lane back in [0,2p).
        x = (x & self.low)+((x>>13) & self.high)
        return (x & self.low)+((x>>13) & self.low)

    def push(self,row):
        p = self.p
        if isinstance(row,dict):
            x = sum((v%p) << (32*i) for i,v in row.items())
        else:
            assert len(row)==self.n
            x = int.from_bytes(b''.join((v%p).to_bytes(4,'little') for v in row),'little')
        i = 0
        while x:
            a = (x & 0xffffffff)%p
            if a:
                if i not in self.piv:
                    self.piv[i] = self.fold(x*pow(a,-1,p))
                    return True
                x = self.fold(x+(p-a)*self.piv[i])
            x >>= 32
            i += 1
        return False

    def count(self):
        return len(self.piv)


def inner(u,v):
    a,b,c,d=u
    e,f,g,h=v
    return a*e+b*f+c*g+d*h,a*f-b*e+c*h-d*g


def target(A):
    """Direct permutation definition of p,F and Newton identities on 1-perp."""
    pr=pi=0
    F=[[[0,0] for _ in V] for _ in V]
    for s in PERMS:
        x,y=1,0
        for i,j in enumerate(s):
            a,b=A[i][j]
            x,y=x*a-y*b,x*b+y*a
        pr+=x
        pi+=y
        for i,j in enumerate(s):
            F[i][j][0]+=x
            F[i][j][1]+=y
    assert pi==0 and pr>0
    tr=[0, sum(F[i][i][0] for i in V), 0, 0, 0]
    for i,j in product(V,repeat=2):
        x=y=0
        for k in V:
            a,b=F[i][k]
            c,d=F[k][j]
            x+=a*c-b*d
            y+=a*d+b*c
        a,b=F[i][j]
        tr[2]+=a*a+b*b
        tr[3]+=a*x+b*y
        tr[4]+=x*x+y*y
    e=[1]
    for k in range(1,5):
        tr[k]-=pr**k
        v=sum((-1)**(j-1)*tr[j]*e[k-j] for j in range(1,k+1))
        assert v%k==0
        e.append(v//k)
    return 32**4*(125*(pr**4-pr**3*e[1]+pr**2*e[2]-pr*e[3])+112*e[4])


def eval_plan(norm):
    """A multiplication DAG: every labelled monomial uses one earlier one."""
    idx={0:0}
    instructions=[]
    for g in graph_codes([4]*6):
        if not g:
            continue
        k=((g & -g).bit_length()-1)//3
        parent=g-(1<<(3*k))
        instructions.append((idx[parent], k, LABEL[g]))
        idx[g]=len(idx)
    assert len(idx)==len(LABEL)
    scale=[(720//size)*norm**(24-2*sum(g)) for g,size in zip(REPS,SIZES)]
    assert all(720%size==0 for size in SIZES)
    return instructions,scale


def evaluate(U,plan,norm):
    A=[[inner(u,v) for v in U] for u in U]
    assert all(A[i][i]==(norm,0) for i in V)
    d=[2*(A[i][j][0]**2+A[i][j][1]**2)-norm*norm for i,j in E]
    dag,scale=plan
    sums=[0]*len(REPS)
    sums[LABEL[0]]=1
    products=[1]
    for q,k,r in dag:
        v=products[q]*d[k]
        products.append(v)
        sums[r]+=v
    return [v*c for v,c in zip(sums,scale)], 720*target(A)


def rank_check(rhs,D):
    N=len(REPS)
    cuts=Rank(N)
    for row in gram_relations(4):
        cuts.push(row)
        if cuts.count()==718:
            break
    assert cuts.count()==718
    print('Independent Gram identities:',cuts.count(),flush=True)
    norm=31
    vectors=[u for u in product(range(-5,6),repeat=4) if sum(x*x for x in u)==norm]
    rng=Random(2166136261)
    plan=eval_plan(norm)
    R=Rank(N)
    for k in range(550):
        row,goal=evaluate([rng.choice(vectors) for _ in V],plan,norm)
        assert 69120*sum(a*b for a,b in zip(rhs,row))==D*goal, 'polynomial identity failed'
        R.push(row)
        if k%100==0:
            print('Exact evaluation rank:',R.count(),flush=True)
        if cuts.count()+R.count()==N:
            break
    assert cuts.count()+R.count()==N
    print('Independent integer evaluations:',R.count(),flush=True)


def main(path):
    global LABEL, REPS, SIZES
    LABEL,REPS,SIZES=orbit_table()
    witness=json.loads(Path(path).read_text())
    den=witness['den']
    scale=witness['scale']
    assert type(den)==type(scale)==int and den>0 and scale>0
    rhs=[0]*len(REPS)
    sizes=[block_coeffs(b,den,rhs) for b in witness['blocks']]
    print('Positive definite Gram blocks:',sizes,flush=True)
    equality_check(witness['blocks'])
    rank_check(rhs,den*scale)
    print('PASS: full rank on the quotient proves the order-six SOS identity.')


if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('rank2_6.json'))

