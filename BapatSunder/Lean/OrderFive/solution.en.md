# The Bapat–Sunder eigenvalue problem at order five

## The question

The permanent of a matrix is its determinant with the signs removed from the permutation sum. For a positive semidefinite Hermitian matrix $A=(a_{ij})$ write

$$
p=\operatorname{per} A,\qquad F_{ij}=a_{ij}\operatorname{per} A(i\mid j),
$$

where $A(i\mid j)$ deletes row $i$ and column $j$. Row expansion gives $F\mathbf 1=p\mathbf1$. **Can another direction have a larger eigenvalue?**

This is the eigenvalue question of Bapat and Sunder, distinct from their Hadamard-product inequality and from permanent-on-top. [Drury (2018), §§2–3](https://files.ele-math.com/articles/mia-21-37.pdf) gives a counterexample in complex rank two at order eight. The order-five counterexample to permanent-on-top discussed there is in a different representation.

**Results.** For complex positive semidefinite matrices of rank at most two:

At order five, $\operatorname{tr}(F^4)\le 2p^4$. Consequently $\lambda_{\max}(F)=p$.

The Lean theorems are [fourth_moment_five](Proof.lean) and [bound_five](Bapat/Five/Proof.lean). The [definition of the bound](Bapat/Basic.lean) is $pI-F\succeq0$.

## Five vectors: count the budget left by one eigenvalue

We already have one eigenvalue $p$. If the sum of fourth powers of the others is bounded by $p^4$, none of them can exceed $p$. Unlike a maximum eigenvalue, that sum is a polynomial in the input. The coefficient 2 is sharp: choose $a$ copies of $(1,0)$ and $5-a$ copies of $(0,1)$ with $1\le a\le4$. Then $p=a!(5-a)!$, and $F/p$ is block diagonal with blocks $J_a/a$ and $J_{5-a}/(5-a)$, where every entry of $J_k$ is one.

Write $A=(u_i^*u_j)$ with $u_i\in\mathbb C^2$. The coefficient formula below shows $p\ge0$ and $F\succeq0$; it applies to general spinors by replacing each $1+z_iX$ by $u_{i0}+u_{i1}X$ and the prefactor $1+\bar z_i z_j$ by $u_i^*u_j$. Rescaling $u_i$ by $c_i$ multiplies every permutation product by $\prod_i |c_i|^2$. A zero vector gives $F=0$ and $p=0$. Otherwise normalize all five vectors.

### The polynomial to certify

To a unit vector $u=(a,b)$ associate its point on the Bloch sphere,

$$
r=(2\operatorname{Re}(\bar a b),\,2\operatorname{Im}(\bar a b),\,|a|^2-|b|^2).
$$

Then $u_i u_i^*=(I+r_i\cdot\sigma)/2$ in the Pauli basis, and $d_{ij}=r_i\cdot r_j=2|a_{ij}|^2-1$. A permutation product splits into traces of products of these projections, one trace per cycle, in row-to-column order. Lean encodes the inverse permutation: column $j$ uses row $i$ precisely when $\pi(j)=i$.

Put $D=16 F$, $P=16 p$. For any expression $g$ let $[g]$ denote the **sum**, not the average, of $g$ over the $120$ labelings of the five vectors. It suffices to compute two entries of $D^2$:

$$
L=2P^4-5|(D^2)_{00}|^2-20|(D^2)_{01}|^2,\qquad
[L]=120\big(2P^4-\operatorname{tr}(D^4)\big).
$$

Indeed $\operatorname{tr}(D^4)=\sum_{ij}|(D^2)_{ij}|^2$; there are five diagonal and twenty ordered off-diagonal positions. This is [raw_eq](Bapat/Five/Orbit.lean). The [entry formulas](Bapat/Five/Core.lean) follow by polarizing the two-coordinate permanent expansion. Equivalently, one may multiply out the cycle traces with the Pauli identity

$$
(a\cdot\sigma)(b\cdot\sigma)=(a\cdot b)I+\mathrm i(a\times b)\cdot\sigma.
$$

Imaginary terms cancel on taking a real part, and a pair of oriented volumes is the determinant of the $3\times3$ cross-Gram matrix. Thus only products of $d_{ij}$ remain. Each input has degree at most four. Think of $d_{ij}^k$ as $k$ edges between vertices $i,j$: the resulting loopless multigraphs have 14,751 labeled possibilities but only 243 types up to relabeling. This compression makes a direct coefficient check practical.

### An exact sum-of-squares certificate

There are three kinds of features, indexed by $t=0,1,2$. For a monomial $m$ in the dot products, they are

$$
m,\quad m r_i,\quad mT_{ij},\qquad
T_{ij}=\frac{r_i r_j^\mathsf T+r_j r_i^\mathsf T}{2}-\frac{d_{ij}}3 I.
$$

Use ordinary multiplication, the Euclidean inner product, and six times the Frobenius inner product respectively. For the third type this gives

$$
6\operatorname{tr}(T_{ij}T_{kl})
=3(d_{ik}d_{jl}+d_{il}d_{jk})-2d_{ij}d_{kl}.
$$

Let $\phi_{ti}$ be the features listed in the three data blocks, $C_t$ their symmetric Gram weights, and $H_t$ the label actions of sizes $12,12,24$. With $r$ denoting the tuple of five vectors, define

$$
M_t=\sum_{i,j}(C_t)_{ij}\sum_{h\in H_t}
\left[\langle\phi_{ti}(r),\phi_{tj}(r\circ h)\rangle\right].
$$

Each $M_t$ is nonnegative. To see why it is enough to act on just one argument, multiply by $|H_t|$ and relabel the outer sum. This changes the two features into their respective sums over $H_t$, with the same $C_t$. The result is a sum of nonnegative quadratic forms. In [the Lean proof](Bapat/Five/Proof.lean) these are the lemmas `paired_roll` and `congr_roll`.

The three matrices have sizes $59,91,53$. Their [congruence certificates](Bapat/Five/Gram.lean) start from positive definite blocks of sizes $45,70,38$, padded with positive diagonal entries. For each padded $B$, a square matrix $W$ makes $W B W^\mathsf T$ symmetric with positive diagonal and strict row diagonal dominance. It follows that $W$ is invertible and $B$ is positive definite. The actual weight $C_t=K B K^\mathsf T$ is therefore positive semidefinite even if $K$ is singular.

The integer identity is

$$
24ds[L]=d(2M_0+2M_1+M_2)+24R,\qquad
d=184569,\quad s=3\cdot 2^{102}.
$$

Here $R$ consists of 89 [correction terms](Bapat/Five/Residual.lean), each a relabeled monomial times a $4\times4$ cross-Gram determinant. They all vanish because the vectors live in $\mathbb R^3$. Hence $[L]\ge0$. Rescaling gives the fourth-moment theorem for the original matrix. Since $p$ is already an eigenvalue, the budget argument proves the claimed upper bound.

**Why the large integers suffice.** The [lookup table](Bapat/Five/Checked.lean) checks all 16,384 slots, and [the lookup proof](Bapat/Five/Lookup.lean) validates the key and the relabeling each time it is used. The coefficient vector is encoded as a sum of signed digits in radix $2^{192}$. A [separate cost bound](Bapat/Five/Track.lean) places the absolute value of each final coefficient strictly below the radix, so reduction modulo the radix followed by division recovers each zero coefficient in turn. The [finite identity](Bapat/Five/Closed.lean) is checked by kernel reduction; [the interpretation](Bapat/Five/Proof.lean) proves it refers to the actual matrix, not a collection of sample evaluations.
