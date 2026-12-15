# The Bapat–Sunder eigenvalue question for six spinors

Let $A=(a_{ij})$ be Hermitian positive semidefinite of order six and rank at most two. Put

$$
p=\operatorname{per}A,\qquad F_{ij}=a_{ij}\operatorname{per} A(i\mid j),
$$

where the minor deletes row $i$ and column $j$. The permanent sums the same products as the determinant, without the permutation signs. The row sums of $F$ are all $p$. Is $p$ its largest eigenvalue?

**Theorem.** In this setting, $\lambda_{\max}(F)=p$. If every diagonal entry of $A$ is positive, the eigenvalue $p$ is simple unless the Gram vectors of $A$ lie on two orthogonal complex lines, both occupied. In that exceptional case its multiplicity is two. If a diagonal entry vanishes, $F=0$ and $p=0$.

This is the **eigenvalue** question in [Drury (2018), §§1–3](https://files.ele-math.com/articles/mia-21-37.pdf), where a complex rank-two counterexample of order eight is given. It is distinct from the Hadamard-product inequality and from permanent-on-top. The result here is computer-assisted and concerns rank at most two, not unrestricted order-six matrices.

## Why a determinant?

The known eigenvector costs one dimension, leaving five eigenvalues to control. One might try to show that the sum of their fourth powers is at most $p^4$. A pole and a small regular pentagon [disprove that stronger bound](../FourthMomentObstruction.md). Instead of asking how large the eigenvalues are, ask whether any can **cross** $p$. The determinant on the remaining five dimensions detects the crossing.

This determinant is quintic. The trick is to pay for its last term with a trace estimate. The polynomial left to certify is only quartic, and this substantially reduces the space of squares needed.

## Normalization and the crossing test

Write $a_{ij}=u_i^*u_j$ for $u_i\in\mathbb C^2$. Rescaling the spinors by $c_i$ multiplies every permutation product by $\prod_i|c_i|^2$. A zero spinor is immediate, so assume $\|u_i\|=1$. For a list $v_1,\ldots,v_m$ the squared norm of the symmetrization of $v_1\otimes\cdots\otimes v_m$, using the average over all permutations, is the permanent of its Gram matrix divided by $m!$. The symmetrized product is nonzero for nonzero vectors, since the corresponding polynomial is a product of nonzero linear forms. Thus $p>0$. By the same inner-product formula, $F$ is $5!$ times the Gram matrix of the six vectors

$$
u_i\otimes\operatorname{Sym}\bigotimes_{j\ne i}u_j .
$$

In particular $F$ is positive semidefinite. On $\mathbf 1^\perp$ let $B=F/p$ denote the restriction. Let $\lambda_1,\ldots,\lambda_5$ be its eigenvalues and $e_j$ their elementary symmetric functions. The [separate sharp trace bound](../SharpTraceSix/solution.en.md) gives

$$
\sum_i\lambda_i=\operatorname{tr}(F)/p-1\le 13/5.
$$

For positive $\lambda_i$, Cauchy–Schwarz implies $e_5/e_4=1/\sum_i\lambda_i^{-1}\le(\sum_i\lambda_i)/25\le13/125$. If an eigenvalue vanishes, the same inequality $125e_5\le13e_4$ holds directly. Consequently

$$
125\det(I-B)= Q+13e_4-125e_5\ge Q,\qquad
Q=125(1-e_1+e_2-e_3)+112e_4 .
$$

For $u=(a,b)$ write $r=(2\Re(\bar a b),2\Im(\bar a b),|a|^2-|b|^2)$. This gives the Bloch unit vector in $\mathbb R^3$, with $d_{ij}=r_i\cdot r_j=2|a_{ij}|^2-1$. Antipodal Bloch vectors represent orthogonal complex lines.

**Certificate lemma.** $Q\ge0$, and if $Q=0$, all six Bloch vectors belong to one unoriented line.

Here is how the lemma finishes the proof. If the points do not lie on one line, keep two nonparallel points fixed and move the other four on the sphere to the first of these points. Then move the second point to the first along an arc avoiding its antipode. Until the very end, the points are not collinear, so $\det(I-B)>0$. At the end $F/p=\mathbf 1\mathbf 1^*/6$, hence $B=0$. The matrix varies continuously: each permutation product is a product of traces of the rank-one projections along the cycles, and the projections depend continuously on the Bloch points. By continuity no eigenvalue can cross 1. Thus $B<I$ at the starting configuration.

If all points lie on one line, each sign class of size $k>0$ contributes a block of $F/p$ with every entry $1/k$. Indeed only permutations preserving the classes can contribute. This gives one eigenvalue 1 per occupied class and zeros otherwise, as claimed.

## Proof of the certificate lemma

### A finite space containing both sides

Write $[f]$ for the mean over all 720 permutations of the six labels. A product of off-diagonal dots $d_{ij}$ is encoded by a loopless multigraph, its exponents being the edge multiplicities. With degree at most four at each vertex there are 478,711 labelled graphs and 1,228 orbits. We work with the corresponding orbit means; they need not be independent.

The real polynomial $T=32^4p^4 Q$ belongs to this span. Indeed $p^j e_j$ is a polynomial of degree $j$ in entries of $F$ and $p$ by Newton's identities applied to the power sums $\operatorname{tr}(F^k)-p^k$. Each permutation product in $p$ or $F$ factors over cycles: a cycle $(i_1,\ldots,i_s)$ contributes $\operatorname{tr}(P_{i_1}\cdots P_{i_s})$ for $P_i=u_i u_i^*=(I+r_i\cdot\sigma)/2$, using the Pauli matrices. In a cycle every label occurs only once. To reduce a Pauli product, use

$$
(a\cdot\sigma)(b\cdot\sigma)(c\cdot\sigma)
=i\det(a,b,c)I+
\big((a\cdot b)c-(a\cdot c)b+(b\cdot c)a\big)\cdot\sigma .
$$

Traces of zero, one or two factors are $2,0,2a\cdot b$. On taking real parts, only even numbers of scalar triple products remain. A product of two triples is a determinant of cross-dot products. This argument preserves the per-label degree bound, with $d_{ii}=1$. Finally $T$ is invariant under relabelling.

### What the certificate stores

For $\ell=0,1,2,3$, expose a nondecreasing list $w$ of $\ell$ labels, allowing repetitions. For a dot monomial $m$ form

$$
m\,\operatorname{STF}(r_{w_1}\otimes\cdots\otimes r_{w_\ell}),
$$

where STF means symmetrize by averaging, then orthogonally remove the traces. For $\ell=0$ the tensor is 1. Keep only features of degree at most two at each label, including the exposed slots. Use increasing lexicographic order first on $w$, then on edge exponents in the order $(0,1),(0,2),\ldots,(4,5)$. For a block marked $t$, group these features under the subgroup preserving the last $t$ labels as a set. An atom is an orbit **sum**, numbered from zero in order of first occurrence.

Use the Frobenius inner product scaled by $1,1,6,30$ at the four orders. The contractions in the verifier can also be checked directly:

* At order two subtract $(a\cdot b)I/3$ from the symmetrized dyad. The two cross-pairings have coefficient 3 and the internal one has coefficient $-2$.
* For a symmetrized tensor $S$ of order three with trace $v_k=\sum_i S_{iik}$, subtract $(\delta_{ij}v_k+\delta_{ik}v_j+\delta_{jk}v_i)/5$. This changes the unscaled inner product of two symmetrized triples by $-3v\cdot v'/5$. Since $v=((a\cdot b)c+(b\cdot c)a+(c\cdot a)b)/3$, the six complete cross-pairings have coefficient 5 and the nine pairings with one internal pair on each side have coefficient $-2$.

In [rank2_6.json](rank2_6.json), each column defines an integer combination $q_{b,j}$ of atoms. Let $d$ be the positive integer `den` and $D$ its product with `scale`. Each $H_b$ is symmetric with row-major lower triangle $d$ times `base` plus the sparse corrections in `plus`. With the scaled inner products just described, the identity is

$$
D\,T = 69120 \sum_b \left[
  \sum_{i,j} (H_b)_{ij}\langle q_{b,i},q_{b,j}\rangle
\right] .
$$

The nine block sizes are $15,23,44,20,61,87,31,81,28$. For each supplied square integer matrix $W_b$ the verifier checks that $W_bH_bW_b^\mathsf T$ has diagonal entries strictly greater than the sums of the absolute off-diagonal entries in their respective rows. In particular it is positive definite, so $W_b$ is nonsingular and $H_b$ is positive definite. This proves nonnegativity, and if $Q=0$ every component $q_{b,j}$ vanishes at **every** label permutation.

### Why the identity test is exact

[verify_six.py](verify_six.py) expands the right side as coefficients of the 1,228 orbit means. For two atoms, transitivity within the left orbit permits replacing it by one representative times the orbit size, since the right atom is invariant under the subgroup and the outer average is over all labels. To compare against $T$ it uses two independent rank bounds.

1. Every four-row, four-column minor of the dot Gram matrix vanishes. The checker multiplies such minors by monomials respecting the degree bound and averages. It certifies 718 independent relations, so the dimension of the function space is at most $1228-718=510$.
2. At 510 configurations of Gaussian-integer spinors, it verifies the identity exactly, computing $p,F$ by direct permutation sums and $T$ by Newton's identities. Each spinor has squared norm 31. Thus an edge contributes an integer numerator $2|u_i^*u_j|^2-31^2$ divided by $31^2$. The checker multiplies orbit averages by $720\cdot31^{24}$ to clear all denominators and evaluates the target on the unnormalized spinors, multiplying it by 720. The resulting matrix of evaluations has rank 510.

Both rank lower bounds are computed modulo the prime 8191, hence hold over the rationals and reals. They meet exactly. Evaluation at the listed points is therefore injective on the entire function space; this is **not** a probabilistic identity test. The modular elimination packs residues into 32-bit lanes. Each lane addition $a+ub$ with $0\le a,b<2p_0$, $0\le u<p_0=8191$ stays below $2^{27}$, and two folds using $2^{13}\equiv1\bmod p_0$ restore the lane bound without carry between lanes. No modular reduction is used for the equalities or the positive-definiteness checks.

### Why zero forces one line

The verifier also checks the following small rational span inclusions by fraction-free elimination. First,

$$
\sum_{M \text{ perfect matching}}\prod_{\{i,j\}\in M}(1-d_{ij}^2)
$$

is a linear combination of the unmarked scalar components modulo averaged four-row Gram minors, now with vertex degree at most two. If $Q=0$ the sum therefore vanishes. Its terms are nonnegative. Partition the points by their unoriented lines. If no class has more than three points, place equal classes contiguously in a list and pair positions $j$ and $j+3$ for $j=1,2,3$. The resulting term is strictly positive. Hence four points are on one line.

Write these four points as $\pm e$, with $a=2,3$ or $4$ plus signs after choosing the orientation and relabelling. For the other two points $u,v$, put $X=e\cdot u$, $Y=e\cdot v$, $Z=u\cdot v$. In the span of the scalar components with zero or one marked label, allowing all choices of that label, the verifier finds

$$
(XY-Z)^2,\qquad
\begin{cases}
1-4XYZ+3Z^2 & a=2,3,\\
5+16XYZ-21Z^2 & a=4 .
\end{cases}
$$

These are polynomial identities in the 14 monomials $X^iY^jZ^k$ with $i+k,j+k\le2$. Thus $Z=XY$ and $Z^2=1$, forcing $X^2=Y^2=1$. This proves the lemma.

## Reproduction

Run from this folder, with Python 3.9 or later:

    python3 -I ../SharpTraceSix/verify_trace_six.py
    python3 -I ../SharpTraceSix/compare_permanent.py
    python3 -I verify_six.py

The middle command is an independent cross-check of the moment formula. All verification uses the standard library and integer arithmetic. Numerical optimization was used to find the certificate, not to verify it. This is not a Lean proof, an external peer review, or a claim of priority.

