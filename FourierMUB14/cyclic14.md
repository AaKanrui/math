# Cyclic 14-roots: finiteness and an exact count with multiplicity

The cyclic $n$-roots are the ordered complex tuples $(x_0,\ldots,x_{n-1})$ satisfying
$$
\prod_{j=0}^{n-1} x_j=1,\qquad
\sum_{j=0}^{n-1}x_jx_{j+1}\cdots x_{j+k-1}=0\quad(1\le k<n)
$$
with indices modulo $n$. The Björck–Saffari conjecture asks whether the solution set is finite precisely for square-free $n$; see [this discussion of the conjecture and the obstruction to the prime-order support method](https://arxiv.org/abs/2608.06335).

**Theorem (computer-assisted).** The cyclic $14$-roots form a finite scheme of length
$$
\boxed{8\,464\,344}.
$$
The same short computation gives lengths $156$ and $34\,940$ at orders $6$ and $10$, respectively. These are **complex** counts, with algebraic multiplicities, without dividing by cyclic shifts or other symmetries. In particular $8\,464\,344$ is not asserted to be the number of distinct roots or the number of unimodular roots.

For context, [Yang et al.](https://arxiv.org/abs/2611.21188) use the known cyclic $10$-root count to study four mutually unbiased bases in dimension ten. The length obtained here supplies the upper bound used in [a separate certificate](fourier14.md), which proves simplicity, counts the physical rays, and excludes four bases containing the Fourier pair. The entire argument uses the **ordinary, undeformed** Fourier matrix.

## 1. A rank certificate for cyclic roots

Let $\zeta=e^{2\pi i/n}$, $M_{jk}=\zeta^{jk}$, and let $L_j$ be the rows of $M$ as linear forms. We use projective coordinates $[z]$ with $z_0=1$. The substitution $x_j=z_{j+1}/z_j$ identifies the torus with the product-one locus, with inverse $z_j=x_0\cdots x_{j-1}$ for $j>0$. In these coordinates the cyclic equations are
$$
\sum_j z_{j+k}z_j^{-1}=n[\,k=0\,]\quad(k\bmod n).
$$
The lag $0$ identity is redundant. Fourier transformation in $k$ gives
$$
(Mz)_j(\overline M z^{[-1]})_j=n,\qquad z^{[-1]}=(1/z_i)_i.
$$
Here the bar conjugates only the constant matrix. In particular each $L_j$ is a unit on this scheme. Since $M^{\mathsf T}\overline M=nI$, these equations are equivalent to
$$
M^{\mathsf T}(Mz)^{[-1]}=z^{[-1]}.
$$
All transformations preserve the local ideals, including in nonreduced cases.

Consider the complement of the $2n$ hyperplanes $z_i=0$ and $L_j=0$ in $\mathbb P^{n-1}$. Assign weights $-1$ to the coordinate hyperplanes and $+1$ to the Fourier hyperplanes. The last equation is the critical equation of
$$
\sum_j\log L_j(z)-\sum_i\log z_i.
$$
Deconing at $z_0=0$ gives an essential affine arrangement; the assigned weight there is minus the sum of the others. The $z_0$ derivative follows from the rest by homogeneity.

By [Varchenko, Lemma 2.8](https://amj.math.stonybrook.edu/html-articles/Files-2015-2024/15-20/), if every dense projective edge has nonzero total weight, all critical points are isolated and the sum of the dimensions of their local critical algebras equals the absolute Euler characteristic of the complement. A projective edge is a nonempty intersection of hyperplanes. It is dense when the arrangement of all hyperplanes containing it is irreducible after quotient by the intersection.

For coordinate indices $A$ and Fourier indices $B$, write
$$
r(A,B)=|A|+\operatorname{rank}_{\mathbb C}M[B,A^c].
$$
This is the rank of the selected normals. We test a stronger condition than Varchenko requires: **no** pair $A,B$ passes all the following tests.
1. $0<|A|=|B|$, and $r(A,B)<n$.
2. Adding any single unused normal increases rank.
3. Deleting any single selected normal leaves rank unchanged.

In fact a dense zero-weight edge would pass test 1 by balance and test 2 because we include every hyperplane containing the edge. It passes test 3 because a coloop (a normal independent of all the others) would split off a rank-one factor, and a balanced edge has at least two normals. Thus ruling out these pairs suffices.

The Euler characteristic of the intersection is $n-r(A,B)$, including zero for the empty intersection. Inclusion-exclusion gives
$$
\chi=\sum_{A,B}(-1)^{|A|+|B|}(n-r(A,B)).
$$

## 2. Two independent integer checks

Both verifiers need only a C++17 compiler. Keep assertions enabled.

```sh
g++ -O3 -std=c++17 cyclic.cpp -o cyclic && ./cyclic
g++ -O3 -std=c++17 cyclic_exact.cpp -o cyclic_exact && ./cyclic_exact
```

### Short check: modular ranks, all conjugates, necklace orbits

[cyclic.cpp](cyclic.cpp) computes $r$ using a large prime $q\equiv1\pmod n$ and a primitive $n$th root in its residue field. Primality and order are checked. Independent translations of $A,B$ do not change rank: they just permute and rescale rows and columns. Thus there are only $1\,182^2$ orbit pairs at $n=14$. The signs and orbit sizes in the Euler sum still count every labelled pair.

For each submatrix take the **maximum** modular rank over the substitutions $\zeta\mapsto w^k$ for every unit $k\bmod n$. They amount to dilating $B$, so one rank table suffices. Reduction cannot increase complex rank. To see that the maximum is exact, write $n=2p$ and $\zeta=-\omega^{(p+1)/2}$ for a primitive $p$th root $\omega$. A minor is some $\sum_{j=0}^{p-1}c_j\omega^j$ with $c_j\in\mathbb Z$. If all its reductions vanish, the polynomial vanishes on all nontrivial $p$th roots modulo $q$, so all its coefficients are congruent modulo $q$. But the difference of any two coefficients has absolute value at most $2n^{n/2}$: use inverse Fourier transformation, in which the trivial frequency cancels, and bound every conjugate minor by Hadamard. The program checks $q>2n^{n/2}$. Thus the coefficients are equal and the minor vanishes in characteristic zero. This applies to every minor larger than the maximum rank.

Modular products and differences before reduction have magnitude at most $2(q-1)^2<2^{63}$, and Euler sums are bounded by $n4^n$. The output is

| $n$ | Necklace representatives | Pairs passing all three tests | $\chi$ |
|---:|---:|---:|---:|
| 6 | 14 | 0 | $-156$ |
| 10 | 108 | 0 | $-34\,940$ |
| 14 | 1,182 | 0 | $-8\,464\,344$ |

The extra connectivity test in the code is never needed here.

### Independent check: symbolic minors and every labelled rectangle

[cyclic_exact.cpp](cyclic_exact.cpp) does not use finite fields, necklaces, or rank elimination. It constructs every square minor up to size $7$ by Laplace expansion in $\mathbb Z[T]/(T^7-1)$ using $\zeta=-T^4$. A determinant vanishes at a primitive seventh root precisely when all seven coefficients coincide, by the cyclotomic minimal polynomial. Every coefficient, including each partial sum, is bounded by $7!=5\,040$ in absolute value. Jacobi's complementary-minor identity and $M^{-1}=\overline M^{\mathsf T}/14$ supply the nonvanishing test above size $7$.

Next the program computes $R(S,T)=\operatorname{rank} M[S,T]$ on all $2^{28}$ labelled rectangles, in increasing row and column cardinalities. On every nonsquare matrix a row or column on the longer side is redundant, so its rank is the maximum after a single deletion on that side. On a singular square use the same rule deleting a column. The full-rank squares are already known.

Now $S=B$, $T=A^c$. The dimension in the Euler summand is $|T|-R(S,T)$ and the sign is $(-1)^{|S|+|T|}$ since 14 is even. For tests 1–3 use $|S|+|T|=14$, $R<\min(|S|,|T|)$, with rank unchanged on deleting any member of either set and increasing by one on adding any nonmember. The strict inequality for $|S|$ follows from test 3. There are again no such pairs. The independent subtotals are:

| Row count $i$ | Singular $i\times i$ minors | Contribution to $\chi$ |
|---:|---:|---:|
| 0, 14 | 0 each | 0 each |
| 1, 13 | 0 each | $-14$ each |
| 2, 12 | 588 each | $-714$ each |
| 3, 11 | 11,760 each | $-17\,584$ each |
| 4, 10 | 85,848 each | $-170\,282$ each |
| 5, 9 | 322,224 each | $-800\,338$ each |
| 6, 8 | 720,692 each | $-1\,935\,976$ each |
| 7 | 910,112 | $-2\,614\,528$ |

This proves the theorem. $\square$

## 3. What the count implies for common unbiased rays

Unimodular cyclic roots correspond bijectively to common unbiased rays for the coordinate and Fourier bases. [The companion certificate](fourier14.md) uses the total count to exhaust the complex solutions and identifies exactly 78,288 unimodular ones.
