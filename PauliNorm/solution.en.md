# Sorting eigenvalues can increase the Pauli norm

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

For an observable $O=\sum_P c_P P$ on $n$ qubits, the Pauli strings $P$ range over tensor products of $I,X,Y,Z$. Set $\|O\|_P=\sum_P |c_P|$. [Refik Mansuroglu's question](https://quantumcomputing.stackexchange.com/q/40971) asks whether a diagonal representative $D$ of $O$ satisfies

```math
\|D\|_P\leq \|UOU^\dagger\|_P \qquad\text{for every unitary }U.
```

There are two readings. Does **every** ordering of the diagonal work? Does **some** ordering work for each spectrum? We disprove the first, even for ascending order. The examples below have another diagonal ordering that is globally optimal, so they leave the second question open.

## Abstract

Two diagonal matrices can have the same spectrum yet different Pauli norms. We compute the difference exactly by a Walsh transform. A second family rules out repeated eigenvalues as the reason for the discrepancy.

## Theorem

Write $D^\uparrow$ for the diagonal obtained by placing the eigenvalues in nondecreasing order on the computational basis, indexed in binary order. For every $n=4+k$, $k\ge 0$, there is a diagonal $D$ with

```math
\min_U\|UDU^\dagger\|_P=\|D\|_P=5,
\qquad \|D^\uparrow\|_P=6.
```

There is also a diagonal $S$ with distinct eigenvalues for which, writing $B=2^k$,

```math
\min_U\|USU^\dagger\|_P=\|S\|_P=56B-1,
\qquad \|S^\uparrow\|_P=\frac{127}{2}B-1.
```

## A route into the proof

A single $Z$ reads one bit. A product of several $Z$'s reads a parity. The Pauli expansion of a diagonal records how much each parity contributes. Sorting preserves the list of values but changes which bit strings receive them. Even a short sum of parities can take more coefficient mass to describe after sorting.

There is a way to recognize a global minimum without searching over unitaries. Each Pauli string is unitary, so the triangle inequality gives $\|O\|_{\mathrm{op}}\leq\|O\|_P$. If all coefficients of a diagonal in the $I,Z$ strings are nonnegative, the all-zero basis vector attains their sum as an eigenvalue. The bound is then tight, and the operator norm is unchanged under unitary conjugation.

## Proof

### Five parity terms

For entries $v_x$ with $0\le x<2^n$, let $s\cdot x$ denote the binary dot product modulo two. Only $I,Z$ strings have nonzero coefficients on a diagonal: every string containing $X$ or $Y$ has zero diagonal. Orthogonality of the parity functions therefore gives

```math
W_v(s)=\sum_x(-1)^{s\cdot x}v_x,
\qquad \|\operatorname{diag}(v)\|_P=2^{-n}\sum_s|W_v(s)|.
```

On four qubits let $Z_j$ read bit $j$, numbered from zero at the least significant bit. Take

```math
D_4=Z_0+Z_1+Z_2+Z_3+Z_0Z_1Z_2Z_3.
```

The five positive coefficients give the global minimum $5$. At a bit string of Hamming weight $h$ the entry is $4-2h+(-1)^h$. Thus the ascending diagonal has five copies of $-3$, ten of $1$ and one of $5$. For its Walsh transform, split into even and odd input positions. If their transforms are $a_s,b_s$, the entries at masks $2s,2s+1$ are $a_s+b_s,a_s-b_s$. Four rounds give

```math
(0,-8,-8,0,-16,8,8,0,-24,0,0,-8,-8,0,0,8).
```

The absolute sum is $96$, hence the norm is $6$. Take $D=D_4\otimes I_B$. Each entry repeats $B$ times consecutively, so sorting commutes with this extension. Appending identities changes neither Pauli norm.

### Distinct eigenvalues

Let $v_i$ be the entries of $D_4$ in their original order. Set $w_i=8v_i+15-2i$ for $0\le i<16$. The old levels are now $32$ apart and the correction spans only $30$, so the correction breaks all ties without crossing levels. Since $15-2i$ is the diagonal of $Z_0+2Z_1+4Z_2+8Z_3$, the new norm is $8\cdot5+15=55$, again a global minimum.

The ascending entries are

```math
(-39,-37,-35,-31,-23,-1,3,5,7,11,13,15,17,19,21,55).
```

Their Walsh transform is

```math
(0,-72,-92,12,-192,48,52,-12,-316,12,8,-48,-60,-12,-8,56).
```

Its absolute sum is $1000$, giving $1000/16=125/2$.

To add $k$ qubits without introducing ties, write an index as $Bi+r$, $0\le r<B$, and set $t_r=B-1-2r$. Define

```math
S_{Bi+r,Bi+r}=B w_i+t_r.
```

Distinct $w_i$ differ by at least $2$, so the blocks are disjoint: their centers are at least $2B$ apart and each radius is $B-1$. Sorting places the blocks in ascending order of $w_i$ and reverses each block. If $w^\uparrow$ is the sorted four-qubit list, the resulting entries are $B w_i^\uparrow-t_r$.

The high-bit term uses only the first four qubits. The low-bit term is a sum of single-site $Z$'s on the other qubits, with weights $1,2,\ldots,2^{k-1}$ and total $B-1$ (zero for $k=0$). The two Pauli supports are disjoint, so the norms add even when the low-bit signs reverse. This gives $55B+B-1$ before sorting and $(125/2)B+B-1$ after sorting. Before sorting all coefficients are nonnegative, proving global optimality.

## Lean verification map

[Proof.lean](Proof.lean) uses the namespace `PauliNorm`. The recursion strips off one qubit at a time. For a block with entries $a,b,c,d$ in row order, twice the coefficients of $I,Z,X,Y$ are $a+d,a-d,b+c,i(b-c)$. Theorems `reconstruct` and `coefficient_formula` check the local inverse and the sum of coefficient magnitudes. Theorem `diagonal_reduction` eliminates the $X,Y$ branches on diagonals.

Instead of the operator norm, `row_bound` uses the absolute row sums. Applying that bound at a largest coordinate of an eigenvector gives `conjugate_bound`, valid even for arbitrary invertible changes of basis. Theorems `sorting_counterexample` and `simple_counterexample` prove the two families, their exact norms, ordering and global minimality for every $k$. Theorem `sorted_unitary_gap` exhibits the unitary conjugation by a permutation matrix for the distinct-eigenvalue family.

## Where the idea came from

The starting example used four one-bit signs and their product. Appending identities preserved the gap but introduced ties. A small binary-weighted perturbation separated the entries. The integer version above chooses a scale that lets the original four-bit calculation determine the exact gap for any number of extra bits.
