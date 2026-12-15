# The Bapat–Sunder eigenvalue question for seven spinors

For a Hermitian positive semidefinite matrix $A=(a_{ij})$ of order seven and rank at most two, set

$$
p=\operatorname{per} A,\qquad F_{ij}=a_{ij}\operatorname{per} A(i\mid j).
$$

The minor deletes row $i$ and column $j$. The permanent is the sum over permutations without signs. Expanding along a row gives $F\mathbf 1=p\mathbf 1$. Is this eigenvalue the largest?

**Theorem.** Yes: $\lambda_{\max}(F)=p$. If no diagonal entry of $A$ vanishes, this eigenvalue is simple except when the Gram vectors occupy exactly two orthogonal complex lines, in which case it has multiplicity two. If a diagonal entry vanishes then $F=0$ and $p=0$.

This is the **eigenvalue** question, not the Hadamard-product inequality or permanent-on-top. [Drury (2018), §§1–3](https://files.ele-math.com/articles/mia-21-37.pdf) gives a complex rank-two counterexample of order eight. The proof below is computer-assisted and concerns only rank at most two.

## How to detect a crossing without computing a determinant

Write $a_{ij}=u_i^*u_j$ with $u_i\in\mathbb C^2$. Replacing $u_i$ by $c_i u_i$ scales every permutation product by $\prod_i|c_i|^2$. A zero vector is immediate, so assume all the $u_i$ have norm one.

The Gram permanent of $m$ vectors is $m!$ times the squared norm of their symmetrized tensor product, using the average over permutations. Indeed, symmetrization is an orthogonal projection. The symmetrized tensor is nonzero for nonzero vectors, since its polynomial is a product of nonzero linear forms. Thus $p>0$. The same inner-product formula shows that $F$ is $6!$ times the Gram matrix of

$$
u_i\otimes\operatorname{Sym}\bigotimes_{j\ne i}u_j .
$$

Restrict $F/p$ to the orthogonal complement of $\mathbf 1$, and call the resulting positive semidefinite operator $B$. Let $e_j$ be the elementary symmetric functions of its six eigenvalues, with $e_0=1$. Set

$$
R_k=\sum_{j=0}^k(-1)^{k-j}e_j,\qquad Q=20R_4-3e_4.
$$

If an eigenvalue of $B$ is 1, the factor $1+t$ cancels from $\det(I+tB)/(1+t)$. The coefficient $R_k$ is then the $k$th elementary symmetric function of the remaining **five** eigenvalues. This is the key: we can test the crossing by a quartic instead of a degree-six determinant.

Here are the two polynomial statements we will certify. With $u_i=(a,b)$ let $r_i=(2\Re(\bar a b),2\Im(\bar a b),|a|^2-|b|^2)$ be its Bloch unit vector. Then $d_{ij}=r_i\cdot r_j=2|u_i^*u_j|^2-1$. In particular antipodal points represent orthogonal complex lines.

1. $25\operatorname{tr} F\le94p$.
2. $Q\ge0$. If $Q=0$, all seven $r_i$ lie on one line through the origin.

At a crossing, $R_1=\operatorname{tr}(F)/p-2\le44/25$. For five nonnegative numbers, $10R_4\le R_1R_3$. For example, writing the numbers as $\mu_i$, define $h_i=\mu_i e_2(\mu_{\ne i})$. The lists $(h_i)$ and $(\mu_i)$ are similarly ordered, since $h_i-h_j=(\mu_i-\mu_j)e_2(\mu_{\ne i,j})$. Therefore $\sum_i\mu_i h_i\ge(\sum_i\mu_i)(\sum_i h_i)/5=3R_1R_3/5$; the left side is $R_1R_3-4R_4$. As $e_4=R_4+R_3$, this gives

$$
Q=17R_4-3R_3\le\left(\frac{17\cdot44}{250}-3\right)R_3
=-\frac{R_3}{125}\le0.
$$

Thus there is no crossing away from a single unoriented line, even when some eigenvalues vanish.

To see which side of 1 the eigenvalues lie on, fix two nonparallel points and move the other five on the unit sphere to the first. Then move the second point to the first along an arc avoiding its antipode. The configuration is not collinear until the endpoint, where $F/p=\mathbf 1\mathbf 1^*/7$ and $B=0$. All entries vary continuously: each permutation product factors into traces of products of the projections $u_i u_i^*$ around its cycles, and those projections are continuous functions of $r_i$. Hence $B<I$ at the start. On a single line, only permutations preserving the two sign classes can contribute. Each occupied class of size $k$ gives an all-$1/k$ block of $F/p$, proving the multiplicity statement.

## Polynomial coordinates

Let $P=8p/3$ and $D=8F/3$. For a set $U$ of labels, let $m_k(U)$ be the sum over all matchings of $k$ disjoint pairs from $U$ of the product of the corresponding dots $d_{ab}$. Thus $m_0(U)=1$. Write $V=\{0,\ldots,6\}$. Then

$$
P=\sum_{k=0}^3(840,280,56,8)_k\,m_k(V),\qquad
D_{ii}=\sum_{k=0}^3(210,70,14,2)_k\,m_k(V\setminus\{i\}).
$$

Here and below tuple indices start at zero. For $i\ne j$ put $U=V\setminus\{i,j\}$. Then

$$
\begin{aligned}
D_{ij}={}&(1+d_{ij})\sum_{k=0}^2(105,35,7)_k m_k(U)\\
&+\sum_{a\in U}\big(d_{ia}+d_{ja}+\mathrm i\det(r_i,r_j,r_a)\big)
\sum_{k=0}^2(35,7,1)_k m_k(U\setminus\{a\}).
\end{aligned}
$$

To derive these formulas choose a random unit spinor $z$ uniformly up to phase. Its projection is $P_z=(I+r\cdot\sigma)/2$ with $r$ uniform on the sphere and $\sigma$ the Pauli matrices. For $m$ factors the expectation of $P_z^{\otimes m}$ equals the symmetric projector divided by $m+1$: in the normalized symmetric basis, the relative phase kills off-diagonal terms and the diagonal entries are $\binom{m}{k}\int_0^1 t^k(1-t)^{m-k}\,dt=1/(m+1)$. Writing $P_i=u_i u_i^*$ gives

$$
p=8!\,\mathbb E\prod_i\operatorname{tr}(P_iP_z),\qquad
F_{ij}=7!\,\mathbb E\operatorname{tr}(P_iP_jP_z)
\prod_{a\notin\{i,j\}}\operatorname{tr}(P_aP_z)\quad (i\ne j).
$$

The latter follows by taking the inner product of the symmetrized products omitting $i$ and $j$ respectively, then multiplying by $a_{ij}$. The diagonal expression is $7!$ times the expectation of the product omitting $i$. Now $2\operatorname{tr}(P_iP_z)=1+r_i\cdot r$ and $4\operatorname{tr}(P_iP_jP_z)=1+d_{ij}+(r_i+r_j)\cdot r+\mathrm i\det(r_i,r_j,r)$. Odd spherical moments vanish; even moments are sums over pairings divided by $(2k+1)!!$, by polarizing $\mathbb E(x\cdot r)^{2k}=\|x\|^{2k}/(2k+1)$. Substitution yields the displayed coefficients.

## The two sum-of-squares identities

Write $[f]$ for the average over all $7!$ relabellings. A dot monomial $m$ is a loopless multigraph: its edge exponents are the edge multiplicities, with $d_{ii}=1$ understood. At order $\ell=0,\ldots,4$, expose a nondecreasing list $w$ of $\ell$ labels, allowing repetitions. Use the feature

$$
m\,\operatorname{STF}(r_{w_1}\otimes\cdots\otimes r_{w_\ell}),
$$

where STF means symmetrize by averaging, then orthogonally remove the traces. The empty tensor is 1. Bound the degree at each vertex, counting both edges and exposed slots, by one for the trace certificate and two for the quartic certificate. Order features lexicographically by $w$, then by edge exponents in the order $(0,1),(0,2),\ldots,(5,6)$.

An atom is an orbit **sum** of features under permutations preserving the final $t$ labels as a set for a block marked $t=0,1,2$. Mark 8 instead fixes labels 5 and 6 individually. Number atoms from zero by first occurrence. The columns of each block give integer combinations $q_{b,j}$ of its atoms. For symmetric matrices $H_b$, write

$$
\mathcal S=\sum_b\left[\sum_{i,j}(H_b)_{ij}\langle q_{b,i},q_{b,j}\rangle\right].
$$

The tensor inner products are Frobenius inner products scaled by $1,1,6,30,840$ in increasing order. To implement them, pair the $2\ell$ slots in all possible ways, multiplying a dot per pair. A pairing with $h$ pairs internal to the first tensor (and thus $h$ internal to the second) has the following coefficient:

| Order | $h=0$ | $h=1$ | $h=2$ |
|---:|---:|---:|---:|
| 0 | 1 | | |
| 1 | 1 | | |
| 2 | 3 | −2 | |
| 3 | 5 | −2 | |
| 4 | 35 | −10 | 8 |

To check the table, identify a symmetric tensor with its homogeneous polynomial $f(x)$. Orthogonal trace removal replaces $f$ by the harmonic polynomial
$f-\|x\|^2\Delta f/(4\ell-2)$ for orders two and three. At order four it gives $f-\|x\|^2\Delta f/14+\|x\|^4\Delta^2 f/280$. Applying the Laplacian verifies harmonicity; any term divisible by $\|x\|^2$ represents a symmetrized metric factor, orthogonal to trace-free tensors. Contract against the second symmetrized tensor: multiplication by $\|x\|^2$ then takes one trace of the latter. For example at order four the unscaled coefficients per pairing are $1/24,-1/84,1/105$: the single trace averages over six pairs, and the double trace over three pair partitions.

**Trace.** In [trace94.json](trace94.json), the first and second tag digits are the order and mark. The columns of `U` give the tensor combinations. The seven Gram matrices `H` have sizes $4,4,6,6,3,7,6$. With positive integers `scale` $=s$ and `g` $=g$ the identity is

$$
s P(94P-25\operatorname{tr}D)=g\big(\mathcal S+\mathcal R\big).
$$

Here $\mathcal R$ is a sum of averages of dot monomials times $4\times4$ minors of the dot Gram matrix, hence zero in three dimensions. Record $(r,x,c)$ encodes coefficient $c$, edge exponents $x$, row labels $(0,1,2,3)$ and column labels $(0,\ldots,r-1,4,\ldots,7-r)$, omitting empty ranges. [verify_trace_seven.py](verify_trace_seven.py) checks all 45 orbit coefficients (22,054 labelled monomials) and proves positive definiteness by integer Schur complements.

**Quartic.** In [rank2_7.json](rank2_7.json), put `den` $=d$ and `scale` $=s$. The lower triangle of $H_b$, read row by row, is $d$ times `base` plus the sparse entries in `plus`. The eleven block sizes are $20,42,80,41,32,104,182,49,146,47,49$. The identity is

$$
ds\,P^4Q=210\,\mathcal S.
$$

The integer matrix $W$ stored under `congruence` makes $WH_bW^{\mathsf T}$ strictly diagonally dominant with positive diagonal. [verify_seven.py](verify_seven.py) checks the row inequalities, either directly or by bounding the correction. In the latter case write $H_b/d=F_0+L$ with $F_0$ the base matrix and $|L|$ bounded entrywise by the integer ceiling $R$ of the absolute correction. The vector $|W|R|W|^{\mathsf T}\mathbf 1$ bounds the absolute row sums of the change. A positive surplus implies positive definiteness, which also implies $W$ is invertible and $H_b$ positive definite. Consequently if $Q=0$ every component $q_{b,j}$ vanishes at every permutation.

## How the quartic identity is checked

Let $E_j$ denote the elementary symmetric functions of the **full** matrix $F/p$. Since $E_j=e_j+e_{j-1}$ for $j\ge1$,

$$
P^4Q=P^4(97-77E_1+57E_2-37E_3+17E_4).
$$

For $M_{ab,cd}=D_{ac}D_{bd}-D_{ad}D_{bc}$, Laplace expansion of the principal minors, followed by averaging, gives

$$
\begin{aligned}
P E_1&=7[D_{00}],\\
P^2 E_2&=21[M_{01,01}],\\
P^3 E_3&=35[D_{00}M_{12,12}-2D_{01}M_{12,02}],\\
P^4 E_4&=35[M_{01,01}M_{23,23}-4M_{01,02}M_{23,13}+M_{01,23}M_{23,01}].
\end{aligned}
$$

For the last line, expand along the first two rows: four of the six terms coincide after relabelling. Take real parts throughout. Two oriented volumes multiply to the determinant of their $3\times3$ cross-dot matrix. In a product inside an average the first factor can be combined over permutations fixing the second; signs on oriented triples are retained. For atom products the same observation replaces the first orbit sum by its size times one representative.

[verify_kernel.cpp](verify_kernel.cpp) works with the 6,684 orbit means of the 20,758,650 labelled dot monomials of maximum vertex degree four. Each edge exponent fits in three bits. The orbit means are **not** independent. To check a vanishing residual the verifier expands each dot by setting

$$
x_i=(X_i+\mathrm iY_i)/\sqrt2,\quad y_i=\bar x_i,\quad z_i=Z_i,\qquad
d_{ij}=x_i y_j+y_i x_j+z_i z_j,\quad z_i^2=1-2x_i y_i
$$

for $r_i=(X_i,Y_i,Z_i)$. It sorts the local exponent triples because the outer expression is an average over all labels. After reduction every coefficient is zero. No rank inference or random interpolation is needed.

For the small integer operations, at most fourteen dots expand into at most $3^{14}$ terms, and eliminating at most fourteen factors $z_i^2$ increases the absolute coefficient sum by at most another $3^{14}$. The contraction histograms are bounded by $105\cdot35\cdot2(7!)^2$. Both bounds fit signed 64-bit arithmetic. The driver checks an absolute-sum bound below $2^{126}$ for the target, accumulated in signed 128-bit arithmetic. Certificate weights and residual comparisons use arbitrary precision.

## Why zero forces collinearity

The verifier checks two small rational span inclusions using fraction-free elimination. First, the scalar components of the unmarked block span, modulo averaged $4\times4$ dot Gram minors times monomials,

$$
\sum_{M:\,3\ \mathrm{disjoint\ pairs}}\prod_{\{i,j\}\in M}(1-d_{ij}^2).
$$

If $Q=0$ this sum vanishes. Group the vectors by unoriented line, listing each class contiguously. If no class has more than four members, pair positions $j$ and $j+4$ for $j=1,2,3$. These three pairs give a strictly positive term, while all other terms are nonnegative. Thus five points lie on one line.

Take them to be $\pm e$ with $a=3,4$ or $5$ plus signs after orienting $e$. For the last two points $u,v$, put $X=e\cdot u,\ Y=e\cdot v,\ Z=u\cdot v$. In the span of scalar components with zero or one marked label, allowing the marked label to vary, the verifier finds

$$
(XY-Z)^2,\qquad
\begin{cases}
1-4XYZ+3Z^2 & a=3,4,\\
6+25XYZ-31Z^2 & a=5.
\end{cases}
$$

These are identities in the fourteen monomials $X^iY^j Z^k$ with $i+k,j+k\le2$. Their simultaneous vanishing gives $Z=XY$ and then $Z^2=1$. Hence $X^2=Y^2=1$, as required.

## Reproduction

From this directory, using a 64-bit Linux system with Python 3.9+, GCC and GMP development headers:

    g++ -O3 -std=c++17 verify_kernel.cpp -lgmpxx -lgmp -o verify_kernel
    python3 -I verify_trace_seven.py
    python3 -I compare_permanent.py
    python3 -I verify_seven.py

Leave assertions enabled. The middle Python command independently compares the projector formulas with direct permutation sums; it is a regression test, not the proof. Numerical optimization located the certificates, but the checks use only integer arithmetic. This is not a Lean formalization, external peer review, or a claim of priority.

