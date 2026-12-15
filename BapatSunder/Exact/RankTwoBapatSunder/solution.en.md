# A sharp fourth-moment inequality for five spinors

## Question and result

For a positive semidefinite Hermitian matrix $A=(a_{ij})$ let

$$
p=\operatorname{per} A, \qquad
F_{ij}=a_{ij}\operatorname{per} A(i\mid j),
$$

where $A(i\mid j)$ deletes row $i$ and column $j$. The permanent sums the same products as the determinant, without the permutation signs. Expanding along a row gives $F\mathbf 1=p\mathbf 1$. Is this eigenvalue the largest one?

This is the **eigenvalue** question of Bapat and Sunder. [Drury (2018), §§2–3](https://files.ele-math.com/articles/mia-21-37.pdf) gave an order-eight counterexample of complex rank two. The familiar order-five counterexample to permanent-on-top involves a different representation, not the block considered here. The Hadamard-product inequality bearing the same names is also a different question.

**Theorem.** For $A\succeq0$ of order five over $\mathbb C$, with $\operatorname{rank} A\le2$,

$$
\operatorname{tr}(F^4)\le 2p^4.
$$

In particular $\lambda_{\max}(F)=p$. If $A$ has no zero diagonal entry, equality in the fourth-moment bound holds exactly when the Gram vectors lie on two orthogonal complex lines, both occupied. Equivalently, in that case $p$ is a repeated eigenvalue of $F$. If $A$ has a zero diagonal entry then $p=0$ and $F=0$.

This is a computer-assisted proof. The finite certificate uses only integer arithmetic. It does not presume any lower-order result. Its scope is complex Gram rank at most two, not arbitrary order-five matrices.

## Why look at the fourth moment?

One eigenvalue is already known. If we can fit the fourth powers of *all the others together* inside $p^4$, no individual eigenvalue can exceed $p$. It is expensive to control a largest eigenvalue as the Gram vectors vary; the trace of a fourth power, by contrast, is a polynomial invariant under permuting the five inputs. The number 2 cannot be lowered: two nonempty orthogonal groups give two eigenvalues equal to $p$ and three zeros.

There is also a reason not to stop at the third moment. Take a unit vector $(0,1)$ and four vectors proportional to $(1,t\zeta)$ for $\zeta\in\{1,i,-1,-i\}$. At $t=1/4$, direct expansion gives the four nonconstant eigenvalues divided by $p$ as

$$
\frac{1}{1+5t^8}\left(1,\ \frac{5t^2}{3},\ \frac{5t^4}{3},\ 5t^6\right).
$$

The sum of their cubes exceeds one. The fourth moment is the first integer moment for which this particular obstruction disappears.

## From spinors to a finite polynomial problem

Write $a_{ij}=u_i^*u_j$ with $u_i\in\mathbb C^2$. Every permutation product is multiplied by $\prod_i|c_i|^2$ under $u_i\mapsto c_i u_i$, so we may assume $\|u_i\|=1$; a zero row is immediate. Set $P_i=u_i u_i^*$. Write $P_i=(I+r_i\cdot\sigma)/2$ in the Pauli basis. Explicitly, for $u=(a,b)$,

$$
r=(2\operatorname{Re}(\bar a b),2\operatorname{Im}(\bar a b),|a|^2-|b|^2), \qquad
d_{ij}=r_i\cdot r_j=2|a_{ij}|^2-1.
$$

Thus $r_i$ is a unit vector in $\mathbb R^3$ and $d_{ii}=1$. A permutation product factors over cycles: each cycle $(i_1\dots i_s)$ contributes $\operatorname{tr}(P_{i_1}\cdots P_{i_s})$. Also $F_{ij}$ sums just those products whose permutation sends $i$ to $j$.

The quantity

$$
D=16^4\big(2p^4-\operatorname{tr}(F^4)\big)
$$

is therefore symmetric in the five vectors and has degree at most four in each. It is a real linear combination of products of $d_{ij}$, still of degree at most four at each vertex. Here is a direct justification. In a cycle trace, the identity

$$
(a\cdot\sigma)(b\cdot\sigma)=(a\cdot b)I+i(a\times b)\cdot\sigma
$$

reduces each product to dot products and scalar triple products. Each input appears at most once. For example, a triple of Pauli factors reduces to $i\det(a,b,c)I$ plus the Pauli vector $(a\cdot b)c-(a\cdot c)b+(b\cdot c)a$. Applying this first to three factors also handles lengths four and five. The terms with an odd number of triple products are imaginary and disappear on taking the real part. A pair of triples is the determinant of the $3\times3$ cross-Gram matrix. This preserves the degree bound.

A monomial in the ten off-diagonal dot products is a loopless multigraph, with edge multiplicities equal to exponents. Let $[m]$ mean the average over all 120 permutations of the labels. There are 14,751 labeled monomials of maximum vertex degree four, and 243 orbits. The verifier enumerates both. In particular $D$ belongs to the span of these 243 averages.

## Certificate

Use three types of polynomials, starting from a dot-product monomial $m$:

1. $m$;
2. $m r_i$;
3. $m T_{ij}$ for $i\le j$, where $T_{ij}=(r_i r_j^\mathsf T+r_j r_i^\mathsf T)/2-d_{ij}I/3$.

For each type keep only terms of degree at most two per vertex, counting the exposed vectors. The inner products are ordinary multiplication, the Euclidean product, and six times the Frobenius product, respectively. In particular,

$$
6\operatorname{tr}(T_{ij}T_{kl})
=3(d_{ik}d_{jl}+d_{il}d_{jk})-2d_{ij}d_{kl}.
$$

For each block $b$ the file [rank2_5.json](rank2_5.json) supplies a list $q_{b,j}$ of integer combinations of these features, a symmetric integer matrix $H_b$, and an integer matrix $W_b$. With the positive integer $s$ stored as `scale`, the identity is

$$
sD=s[(1-d_{12}^2)^2(1-d_{34}^2)^2]+\sum_b\left[\sum_{j,k}(H_b)_{jk}\langle q_{b,j},q_{b,k}\rangle\right].
$$

The first term is also a square averaged over labelings. The eight matrix orders are $9,13,16,13,31,33,19,40$. Every $W_b H_b W_b^\mathsf T$ has strictly positive diagonal greater than the sum of the absolute off-diagonal entries of its row. It is positive definite, so the square matrix $W_b$ is nonsingular and $H_b$ is positive definite. Each block is therefore a sum of squares, including when the features are vector or tensor valued.

**Why the identity check is conclusive.** The checker computes the right side directly as coefficients of the 243 orbit averages. To compare with the left side it builds two complementary rank bounds:

* Every $4\times4$ minor of $(d_{ij})$ vanishes in dimension three. Multiply one principal and one nonprincipal minor by all monomials that respect the degree bounds, put $d_{ii}=1$, and average. Modular elimination finds 89 independent relations among the 243 averages. The space of functions they span has dimension at most $243-89=154$.
* Evaluate those 243 averages on 154 tuples of integer spinors, after normalization, clearing denominators. The evaluation matrix has rank 154 modulo 1,000,003. Consequently evaluation on this list is injective on the entire span. The checker enumerates all 120 permutations for each tuple and compares both sides **over the integers**, not merely modulo a prime.

Both modular ranks give lower bounds on rational rank. The two bounds meet: these are unisolvent evaluations, not empirical tests. Choosing the tuples by a fixed pseudorandom seed only shortens the file; the rank and every identity are checked at run time. For unnormalized integer spinors the common multiplier on each evaluation is $120(\prod_i\|u_i\|^2)^4$, with the factor 120 accounting for the orbit average.

## Spectral conclusion and equality

The matrix $F$ is Hermitian. In fact, if $q_i$ is the symmetrized tensor product of all spinors except $u_i$, using the average of the $4!$ permutations, then $F$ is $4!$ times the Gram matrix of $u_i\otimes q_i$. Also $p$ is $5!$ times the squared norm of the symmetrized product of all five spinors. It is positive for nonzero spinors, since the corresponding product of nonzero binary linear forms is nonzero.

Remove the eigenvalue $p$ associated to $\mathbf 1$. The sum of the fourth powers of the remaining eigenvalues is at most $p^4$. This proves the eigenvalue bound. If another eigenvalue is $p$, the remaining three must vanish. Conversely, equality in the moment bound alone requires an argument: it is not a consequence of the eigenvalue bound alone.

The additional square in the certificate implies that equality forces *every* two disjoint pairs of indices to contain a pair of parallel or antiparallel Bloch vectors. Thus at least four of the five vectors lie on one real line. Indeed, if a largest collinear class has size two or three, take two members and match them with two outsiders; if it has size one, any two disjoint pairs work.

Rotate the four collinear Bloch vectors to the north or south pole. Every cycle trace is linear in the remaining projector and depends only on its diagonal: all other projectors are diagonal. Thus both $F$ and $p$ are convex combinations of the corresponding two quantities when the last point is replaced by the north and south pole. If the last point is off the axis, $F/p$ is a strict convex combination of the two normalized matrices. In the polar configurations these are distinct orthogonal projectors onto the vectors constant on each nonempty group, of ranks at most two. Consequently the eigenvalues of $F/p$ are in $[0,1]$, and strict convexity of the squared Frobenius norm gives

$$
\operatorname{tr}((F/p)^4)\le\operatorname{tr}((F/p)^2)<2.
$$

This leaves only polar configurations with both poles occupied, which give equality directly. Opposite Bloch vectors correspond to orthogonal complex lines.

## Reproduction

Run `python3 -I verify_five.py` from this directory. The [verifier](verify_five.py) uses only the Python standard library. Its feature ordering is fixed by lexicographic vertex pairs, then lexicographic edge multiplicities; feature indices are zero-based. It computes products of the stated features symbolically and evaluates the independent left side by permutation enumeration. There is no floating-point step in the proof check.

The search for the identity used floating-point semidefinite optimization, followed by exact rational reconstruction. Neither the search algorithm nor its tolerances are trusted by the verifier. This certificate is not a Lean formalization.
