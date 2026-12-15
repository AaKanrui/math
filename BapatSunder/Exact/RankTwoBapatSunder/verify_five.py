#!/usr/bin/env python3
"""Standalone exact certificate for the order-five rank-two Bapat--Sunder eigenvalue inequality.
Usage: python3 verify_five.py [rank2_5.json]
Only Python's standard library, integer arithmetic; no numeric optimization or Lean is required.
"""
from itertools import combinations, combinations_with_replacement, permutations
from collections import defaultdict
from random import Random
import math, json, sys
from pathlib import Path

if not __debug__:raise RuntimeError("run with assertions enabled")
V = tuple(range(5))
E = list(combinations(V, 2))
ED = [[0 for _ in V] for _ in V]
for k,(a,b) in enumerate(E):
    ED[a][b]=ED[b][a]=1<<(3*k)
PERMS = tuple(permutations(V))

def graph_codes(caps):
    """Lex ordered edge exponent tuples, packed into ten 3-bit lanes."""
    c=list(caps)
    def visit(k,h):
        if k==len(E):
            yield h
            return
        a,b=E[k]
        for v in range(min(c[a],c[b])+1):
            c[a]-=v;c[b]-=v
            yield from visit(k+1,h+v*ED[a][b])
            c[a]+=v;c[b]+=v
    yield from visit(0,0)

def unpack(h):
    return tuple((h>>(3*k))&7 for k in range(len(E)))

def orbit_table():
    labels={};orbs=[]
    for h in graph_codes([4]*5):
        if h in labels:continue
        exp=unpack(h)
        pts={sum(t*ED[s[i]][s[j]] for (i,j),t in zip(E,exp)) for s in PERMS}
        for q in pts:
            assert q not in labels
            labels[q]=len(orbs)
        orbs.append(sorted(pts))
    assert len(labels)==14751 and len(orbs)==243
    return labels,orbs

LABEL,ORBS=orbit_table()
BASIS = [
    [(h,-1,-1) for h in graph_codes([2]*5)],
    [(h,i,-1) for i in V for h in graph_codes([2-int(v==i) for v in V])],
    [(h,i,j) for i,j in combinations_with_replacement(V,2)
       for h in graph_codes([2-int(v==i)-int(v==j) for v in V])]
]

def gram_matrix(block):
    dim=len(block['columns'])
    vals=block['values']
    assert dim>0 and len(vals)==dim*(dim+1)//2
    assert all(type(x)==int for x in vals)
    H=[[0]*dim for _ in range(dim)]
    k=0
    for i in range(dim):
        for j in range(i+1):
            H[i][j]=H[j][i]=vals[k]
            k+=1
    # Certify H positive definite by exact diagonal dominance of W H W^t.
    W=block['congruence']
    assert len(W)==dim and all(len(t)==dim and all(type(v)==int for v in t) for t in W)
    WH=[[sum(u*v for u,v in zip(a,b)) for b in H] for a in W]
    M=[[sum(u*v for u,v in zip(a,b)) for b in W] for a in WH]
    assert all(2*row[i]>sum(map(abs,row)) for i,row in enumerate(M))
    return H

def block_coeffs(block,out):
    t=block['type']
    assert t in (0,1,2)
    basis=BASIS[t]
    H=gram_matrix(block)
    # Compress equal coefficient rows; no identity of the construction is assumed.
    rows=[[] for _ in basis]
    for j,col in enumerate(block['columns']):
        used=set()
        for i,v in col:
            assert type(i)==type(v)==int and 0<=i<len(rows) and i not in used
            used.add(i)
            rows[i].append((j,v))
    groups=defaultdict(list)
    for b,row in zip(basis,rows):
        if row:groups[tuple(row)].append(b)
    keys=list(groups)
    for a,r in enumerate(keys):
        u=[sum(row[j]*y for j,y in r) for row in H]
        for b in range(a+1):
            s=keys[b]
            w=(1 if a==b else 2)*sum(u[j]*y for j,y in s)
            if not w:continue
            for h,i,j in groups[r]:
                for f,k,l in groups[s]:
                    if t==0:
                        out[LABEL[h+f]]+=w
                    elif t==1:
                        out[LABEL[h+f+ED[i][k]]]+=w
                    else:
                        # 6 times Frobenius product of two traceless symmetric dyads
                        out[LABEL[h+f+ED[i][k]+ED[j][l]]]+=3*w
                        out[LABEL[h+f+ED[i][l]+ED[j][k]]]+=3*w
                        out[LABEL[h+f+ED[i][j]+ED[k][l]]]-=2*w
    return len(H)

class Rank:
    """Exact modular rank, hence a lower bound on the rank over Q."""
    p=1000003
    def __init__(self):
        self.rows={}
    def push(self,row):
        p=self.p
        x=[int(v)%p for v in row]
        for i in range(len(x)):
            if not x[i]:continue
            if i in self.rows:
                u=x[i]; y=self.rows[i]
                for j in range(i,len(x)):x[j]=(x[j]-u*y[j])%p
            else:
                iv=pow(x[i],-1,p)
                self.rows[i]=[a*iv%p for a in x]
                return True
        return False
    def count(self):
        return len(self.rows)

def gram_relations():
    """Symmetrized 4x4 Gram minors times admissible monomials."""
    for a,b in ((4,3),(4,4)):
        rows=[i for i in V if i!=a]
        cols=[i for i in V if i!=b]
        shifts=[]
        for y in permutations(cols):
            sg=(-1)**sum(x1>x2 for k,x1 in enumerate(y) for x2 in y[k+1:])
            shifts.append((sum(ED[i][j] for i,j in zip(rows,y)),sg))
        for h in graph_codes([4-int(i!=a)-int(i!=b) for i in V]):
            row=[0]*len(ORBS)
            for m,s in shifts:row[LABEL[h+m]]+=s
            yield row

def inner(u,v):
    a,b,c,d=u;e,f,g,h=v
    return (a*e+b*f+c*g+d*h,a*f-b*e+c*h-d*g)

def target(A):
    """(16)^4 (2 per(A)^4 - tr(F(A)^4)), by direct permutation enumeration."""
    pr=pi=0
    F=[[[0,0] for _ in V] for _ in V]
    for s in PERMS:
        x,y=1,0
        for i,j in enumerate(s):
            a,b=A[i][j];x,y=x*a-y*b,x*b+y*a
        pr+=x;pi+=y
        for i,j in enumerate(s):F[i][j][0]+=x;F[i][j][1]+=y
    assert pi==0
    h=0
    for i in V:
        for j in V:
            x=y=0
            for k in V:
                a,b=F[i][k]; c,d=F[k][j]
                x+=a*c-b*d;y+=a*d+b*c
            h+=x*x+y*y
    return 16**4*(2*pr**4-h)

def eval_basis():
    """Product indices for (product of 5 squared spinor norms)^4 times 120 times the orbit mean."""
    terms=[]
    for orb in ORBS:
        zz=[]
        for h in orb:
            de=[4]*5
            factors=[]
            for k,((i,j),a) in enumerate(zip(E,unpack(h))):
                if a:
                    de[i]-=a;de[j]-=a
                    factors.append(4*k+a-1)
            for i,a in enumerate(de):
                assert 0<=a<=4
                if a:factors.append(40+4*i+a-1)
            zz.append(tuple(factors))
        terms.append((120//len(orb),zz))
    return terms

def evaluate(U,table):
    A=[[inner(u,v) for v in U] for u in U]
    norm=[A[i][i][0] for i in V]
    assert min(norm)>0
    # Bloch dot product = 2 |Aij|^2/(Aii Ajj) - 1.
    d=[2*(A[i][j][0]**2+A[i][j][1]**2)-norm[i]*norm[j] for i,j in E]
    powers=[v**a for v in d+norm for a in range(1,5)]
    row=[]
    for scale,terms in table:
        tot=0
        for idx in terms:
            r=1
            for k in idx:r*=powers[k]
            tot+=r
        row.append(scale*tot)
    return row,target(A)*120

def main(path):
    witness=json.loads(Path(path).read_text())
    D=witness['scale']
    assert type(D)==int and D>0
    rhs=[0]*len(ORBS)
    sizes=[block_coeffs(x,rhs) for x in witness['blocks']]
    assert witness['extra']==1
    # Add D times the symmetrized product (1-d01^2)^2(1-d23^2)^2.
    for j,a in enumerate((1,-2,1)):
        for k,b in enumerate((1,-2,1)):
            rhs[LABEL[2*j*ED[0][1]+2*k*ED[2][3]]]+=D*a*b
    print('Exact positive-definite blocks:',sizes,flush=True)
    p=Rank.p
    assert all(p%i for i in range(2,math.isqrt(p)+1))
    cuts=Rank()
    for v in gram_relations():cuts.push(v)
    print('Independent zero relations:',cuts.count(),flush=True)
    R=Rank();rng=Random(20261215);table=eval_basis()
    for _ in range(len(ORBS)+3):
        U=[]
        while len(U)<5:
            u=tuple(rng.randint(-4,4) for _ in range(4))
            if any(u):U.append(u)
        row,goal=evaluate(U,table)
        assert sum(a*b for a,b in zip(rhs,row))==D*goal, 'polynomial identity failed'
        R.push(row)
        if cuts.count()+R.count()==len(ORBS):break
    assert cuts.count()+R.count()==len(ORBS)
    print('Independent exact evaluations:',R.count())
    print('PASS. Full rank on the quotient: the identity holds on all five Bloch vectors.')
if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('rank2_5.json'))
