# Vector stability for the weighted Johnson graph

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

[Jan Nienhaus’s MathOverflow question 501495](https://mathoverflow.net/questions/501495/on-the-largest-eigenvalue-of-a-certain-graph-laplacian) first asks what can be said about the largest eigenvalue of a general nonnegative weighted adjacency operator, called “Laplacian-like” in the post. Its concrete second question concerns $k$-subsets of $\{1,\dots,n\}$: an exchange $i\mapsto j$ has weight $\lambda_i\lambda_j$, with $\lambda_i\ge0$ and $\sum_i\lambda_i^2=1$. Which weights maximize the top eigenvalue? The conjectured optimizer has all weights equal, with a constant eigenvector; its eigenvalue is $k(n-k)/n$.

For this Johnson family, the sum-of-squares identity below yields the upper bound $k(n-k)/n$, attained by equal-magnitude weights and a phase-corrected constant vector. At equality, both edge residuals vanish: picking any subset with a nonzero entry forces $|w_i|^2=|w_j|^2$ across every exchange incident to it. Thus all weight magnitudes coincide, and connectedness forces the phase-corrected eigenvector to be constant. The quantitative question is how small the Rayleigh-quotient deficit must be for a test vector to lie close to that maximizing line.

## Abstract

A nearly maximal Rayleigh quotient forces the test vector, after removing the phases of the weights, to be nearly constant. The proof turns a local sum of squares into the Dirichlet energy of exchanges involving one fixed site. It gives the exact stability constant at the two end ranks and bounds it within a factor $n/(n-1)$ at every rank.

## Theorem

Let $1\le k<n$, $\ell=n-k$, and $\sum_i|w_i|^2=1$. On the set of $k$-subsets, define the Hermitian matrix $A$ by $A_{S,T}=w_i\overline{w_j}$ when $T=S-i+j$ with $i\in S$, $j\notin S$, and zero otherwise. Choose phases $\theta_i$ with $w_i=\theta_i|w_i|$ and $|\theta_i|=1$ (arbitrary at zero weights). Put $\Phi_S=(\prod_{i\in S}\theta_i)/\sqrt{\binom nk}$. For every unit vector $f$,

```math
\frac{k\ell}{n}-\langle f,Af\rangle\ge\frac{k\ell}{n^2}\left(1-|\langle\Phi,f\rangle|^2\right).
```

The optimal uniform coefficient lies between $k\ell/n^2$ and $k\ell/[n(n-1)]$. It equals $1/n$ when $k=1$ or $\ell=1$.

## A route into the proof

If the weights have equal magnitudes, positive weights give constant row sums and the flat vector is an extremizer. For complex weights it is flat *after removing a predictable phase on each subset*. This suggests asking a quantitative question: how much Rayleigh loss does a visible fluctuation in that phase-corrected vector cost?

The existing sum of squares lives on edges, so look for an ordinary edge difference hiding inside it. Write $u_i=|w_i|$ and add the two local residuals: the mixed coefficients disappear and leave $(u_i+u_j)(x_S-x_T)$. Squaring produces a term with coefficient $u_i^2+u_j^2$ and a nonnegative cross term. Collect the $u_h^2$ terms for a fixed site $h$: they involve exactly the edges that add or remove $h$, which form its star-exchange graph. This is the point where a weighted spectral problem becomes a question about an unweighted graph gap.

The example with one weight zero is a useful check on every proposed constant. The graph then splits according to whether a subset contains that site. A vector that is constant on each block reduces the obstruction to a two-variable calculation. The same example suggests trying to close the gap exactly when the subsets consist of a single vertex.

## Proof

Write $D=k\ell/n-\langle f,Af\rangle$ for the deficit. This vector estimate complements the earlier estimate for the weights: it is the phase-corrected vector itself that must be nearly flat. By the min–max principle, the second largest eigenvalue of $A$ is at most $k\ell/n-k\ell/n^2$. This is an absolute ceiling, not a gap from the actual top eigenvalue for arbitrary weights.

### The general bound

Gauge $f$ to $x_S=(\prod_{i\in S}\overline{\theta_i})f_S$. Write $u_i=|w_i|$, $a=\ell/n$, and $b=k/n$. On an unordered exchange edge $S=R+i$, $T=R+j$, set $X=u_jx_S-u_ix_T$ and $Y=u_ix_S-u_jx_T$. The edge contributes $a|X|^2+b|Y|^2$. Its difference from $ab(u_i^2+u_j^2)|x_S-x_T|^2$ is

```math
|aX-bY|^2+2ab u_i u_j|x_S-x_T|^2.
```

The scalar Lean lemma applies to both real coordinates. To see why the edge contributions sum to $D$, expand the squares. At a fixed $S$, the coefficient of $|x_S|^2$ is

```math
ak\sum_{j\notin S}u_j^2+b\ell\sum_{i\in S}u_i^2=k\ell/n.
```

The cross term of an edge is $-2u_i u_j\operatorname{Re}(\overline{x_S}x_T)$ since $a+b=1$. These match the diagonal and off-diagonal terms of the deficit. Regrouping the single-site terms gives at least $ab$ times the average of the star-exchange energies, with weights $u_h^2$.

#### The star-exchange gap

Fix the center $h$ and write $\tau_i=(h\,i)$, with $\tau_h$ the identity. For a real function $z$ on the slice let $\mu$ be its mean and set

```math
(Pz)(S)=\sum_i z(\tau_i S)-\mu.
```

Each swap is an involution and subtracting the mean is a symmetric operation, so $P$ is symmetric. We show that no eigenvalue exceeds $n-1$. Suppose instead that $Pz=\lambda z$ with $\lambda>n-1$ and $z\ne0$.

Pick $i,j\ne h$. For $\sigma=(i\,j)$ put $d(S)=z(S)-z(\sigma S)$. Since conjugation by $\sigma$ permutes the star swaps, $\lambda d(S)=\sum_a d(\tau_a S)$. **At least one summand is zero.** If $i,j$ have the same membership in $S$, take $a=h$. Otherwise swap $h$ with the one whose membership differs from that of $h$. Now $i,j$ agree. A positive maximum $M$ of $d$ would give $\lambda M\le(n-1)M$, impossible. As $d(\sigma S)=-d(S)$, we conclude $d=0$.

That leaves the swaps $\tau_j$. In the sum for $(Pz)(\tau_j S)$ the terms for $h,j$ trade places. Every other term is unchanged because $\tau_a\tau_j=(a\,j)\tau_a$ and $z$ is invariant under swaps away from $h$. Thus $z$ is invariant under all swaps, hence constant: one can turn any $k$-set into any other by exchanging elements of their differences. But $P$ acts on constants by $n-1$.

Finally $\sum_S z(S)(Pz)(S)\le(n-1)\sum_S z(S)^2$. Expanding the left side gives

```math
n\sum_S z(S)^2-\sum_{\{S,T\}\text{ in the star}}(z(S)-z(T))^2-\mu\sum_S z(S).
```

So each star energy dominates $\sum_S(z(S)-\mu)^2$. Apply this to the two real coordinates of $x$ and average with weights $u_h^2$ to obtain the claimed bound.

### An upper bound on the best coefficient

Set the weight at a vertex $h$ to zero and every other weight to $1/\sqrt{n-1}$. Use a test vector equal to $1$ on sets avoiding $h$ and $-k/\ell$ on sets containing it. On these blocks the deficits per unit squared norm are $k^2/[n(n-1)]$ and $\ell^2/[n(n-1)]$, respectively. The vertex fractions are $\ell/n$ and $k/n$. The total deficit divided by the number of vertices is $k^2/[n(n-1)]$, and the centered squared norm divided by that number is $(k\ell/n^2)(1+k/\ell)^2=k/\ell$. The resulting ratio is $k\ell/[n(n-1)]$, approachable with nonzero weights by continuity.

### Exact constant when one rank parameter is one

The star bound alone falls short. For $k=1$ the exact coefficient is $1/n$, obtained by keeping the discarded square $|aX-bY|^2$. For $n=2$ the flat and centered lines have eigenvalues $u_1u_2$ and $-u_1u_2$, so the centered loss is at least $1/2$. For $n\ge3$, write $x=m\mathbf1+y$ with $\sum_i y_i=0$. Put

```math
X_0=\|y\|^2,\quad S=\sum_i u_i,\quad r=\min_i u_i,\quad
V=1-S^2/n,\quad T=\sum_i u_i^2|y_i|^2,\quad H=\sum_i u_i y_i.
```

Multiply the edge identity by $n^2$ and sum. Its first term is $(n-1)(X_0+nT)$, since the star at $i$ has energy $\sum_j|y_i-y_j|^2=X_0+n|y_i|^2$. The cross term is at least $2(n-1)SrX_0$: the weighted complete-graph energy is $S\sum_i u_i|y_i|^2-|\sum_i u_i y_i|^2$. Write $u=r\mathbf1+v$ and apply weighted Cauchy–Schwarz to $v$, using $\sum_i v_i\le S$.

To keep track of the residual without an exterior product, put $z_i=n m u_i + u_i y_i - (n-1)S y_i/n$. Expanding the square gives the exact identity

```math
\begin{aligned}
&\sum_{i<j}|u_j((n-1)x_i+x_j)-u_i((n-1)x_j+x_i)|^2\\
&\quad=(n-1)^2(VX_0-|H|^2)+n\sum_i|z_i|^2-\left|\sum_i z_i\right|^2 .
\end{aligned}
```

The last two terms together are nonnegative by Cauchy–Schwarz. Thus the part of the residual we need is exactly a Gram determinant, times $(n-1)^2$.

Cauchy–Schwarz on the centered space gives $|H|^2\le VX_0$. Also $|H|^2\le(n-1)T$: for real centered $y$, keep only the terms whose sign agrees with $H$ and apply Cauchy–Schwarz to those at most $n-1$ terms. For complex $y$, apply the real argument to each coordinate. Since $n/(n-1)\le n-1$, these estimates imply

```math
nT+(n-1)(VX_0-|H|^2)\ge\frac{nVX_0}{n-1}.
```

Cauchy–Schwarz on the sites other than a minimizing site gives $(S-r)^2\le(n-1)(1-r^2)$, hence $S^2-(n-1)\le2Sr-nr^2$ and $nV+2(n-1)Sr\ge1$. Combining the three terms yields $n^2D\ge nX_0$. The obstruction gives the matching constant. Taking complements interchanges $k$ and $\ell$ and conjugates the weights, so $\ell=1$ follows. For the middle ranks the two bounds differ by a factor $n/(n-1)$.

## Lean verification map

[Proof.lean](Proof.lean): `WeightedJohnson.bound`, `WeightedJohnson.extremizers`, `WeightedJohnson.stability`, and `WeightedJohnson.equality_vector` cover the original-family optimization and weight stability. In `MathResearch.JohnsonStability`, `rank_one` and `rank_co_one` prove the $1/n$ bound directly for the complex Johnson form at both end ranks. The proof uses the variance identity above in real coordinates, then combines real and imaginary parts. `singleton_sharp` constructs a real equality example with positive centered mass in site coordinates. For all ranks, `Star.starGap` proves the unweighted estimate by the transposition argument above. `vector_stability` combines it with phase removal and the sum of squares to bound the complex form for arbitrary test vectors. `one_hole_witness` proves the upper bound on the optimal coefficient by constructing the example above, with the test vector scaled by $\ell$. It counts exchanges in both directions to obtain the two block sizes and checks that the centered squared norm is positive.

## Where the idea came from

An initial bound applied $2ab\le a^2+b^2$ in two ways on each edge to obtain $\ell p$ and $k(1-p)$, where $p$ is the mean occupied squared weight of a unit test vector. The same optimum also follows from Eqs. (9)–(10) of [Tennie, Vedral, and Schilling](https://arxiv.org/abs/1707.07004) on hard-core bosons. Extending to complex weights led to the explicit sum of two squares and the equality characterization, from which the star-exchange lower bound, the single-zero-weight obstruction, and the exact end-rank constant were derived.

## References

[MathOverflow 501495](https://mathoverflow.net/questions/501495/) (problem context).
