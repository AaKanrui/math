# A sharp bound for commuting blocks, and why near-commutation fails

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

In [MathOverflow #396612](https://mathoverflow.net/questions/396612/find-a-uniform-lower-bound-for-a-positive-semidefinite-matrix-inequality), Nicole considers a real symmetric matrix $H=\operatorname{diag}(H_1,\dots,H_m)$ with positive semidefinite $d\times d$ blocks. Write $x=(x_1,\dots,x_m)$ and let $M$ subtract the block mean:

```math
\bar x=\frac1m\sum_{i=1}^m x_i,\qquad (Mx)_i=x_i-\bar x.
```

For fixed $\mu>0$, is there a constant $t>0$, independent of $H$, such that

```math
(H+\mu M)^2\succeq t\mu^2 M^2?
```

Here $\succeq$ denotes the positive semidefinite order. Since the operators being squared are symmetric, the question is whether $\|(H+\mu M)x\|^2\ge t\mu^2\|Mx\|^2$ for every $x$. The case $m=1$ is vacuous, so take $m\ge2$.

## Abstract

A $4\times4$ example rules out a positive constant. The failure persists for fixed $m,d\ge2$, even if the blocks are positive definite with identical spectra and converge to the same matrix. For pairwise commuting blocks the best constant is $1/m$. Relative control around a positive scalar gives another bound without requiring commutation.

## Theorem

For fixed $m\ge2$, $d\ge1$ and $\mu>0$, the infimum of

```math
Q(H,x)=\frac{\|(H+\mu M)x\|^2}{\mu^2\|Mx\|^2},\qquad Mx\ne0,
```

is $1/m$ over pairwise commuting positive semidefinite blocks. Over all positive semidefinite blocks it is $1/m$ for $d=1$ and zero for $d\ge2$. These values also hold for complex Hermitian blocks. Replacing $H$ by $H/\mu$ reduces the proof to $\mu=1$.

## A route into the proof

The mean is invisible to $M$ but visible to $H$. Give two vectors opposite first coordinates and the same large second coordinate. A tiny tilt in each block can then turn the common coordinate into a contribution just large enough to cancel the first coordinate.

For an integer $q\ge2$ and signs $s=\pm1$, take the two blocks and test vectors

```math
H_s=\begin{pmatrix}q^2&sq\\sq&1\end{pmatrix}
=\binom{sq}{1}\begin{pmatrix}sq&1\end{pmatrix},
\qquad x_s=\binom{sq}{-(q^2+1)}.
```

Then $(Mx)_s=(sq,0)^\top$ and $H_s x_s=(-sq,-1)^\top$. Only $(0,-1)^\top$ remains, so $Q=1/q^2$. The blocks here grow with $q$. Is that necessary?

## Proof: bounded blocks in every dimension

Choose signs $s_1,\ldots,s_m\in\{-1,1\}$ of both kinds. Let $c$ be their mean and put $\delta_i=s_i-c$. For $r>0$ take

```math
v_i=\binom{1}{s_i r},\qquad
P_i=\frac{v_iv_i^\top}{1+r^2},\qquad
x_i=\binom{s_i+(1+r^2)c}{-(2+r^2)/r}.
```

Use zeros in the remaining coordinates if $d>2$. Each $P_i$ is an orthogonal projection of rank one. With $H_i=P_i$, the entire computation is

```math
\begin{aligned}
(Mx)_i&=(\delta_i,0)^\top,\\
v_i^\top x_i&=-(1+r^2)\delta_i,\\
((H+M)x)_i&=(0,-s_i r\delta_i)^\top.
\end{aligned}
```

Thus $\|Mx\|^2=\sum_i\delta_i^2=m(1-c^2)>0$ and $Q=r^2$. Taking $r=1/q$ gives rational data. If $P_0$ projects onto the first axis, then $\|P_i-P_0\|_{\mathrm F}^2=2r^2/(1+r^2)$ by summing the squared entries. Thus all blocks converge to $P_0$ as $r\downarrow0$. In particular all commutators tend to zero.

To make the blocks positive definite, use $P_i+r^4 I_d$. Their spectra are identical, with eigenvalues $1+r^4$ and $r^4$ of multiplicities $1$ and $d-1$. Since $\|x\|=O_m(1/r)$, the change in the residual has norm $r^4\|x\|=O_m(r^3)$. The denominator stays fixed, so the quotient still tends to zero. For general $\mu$ multiply these blocks by $\mu$.

## Proof: the sharp commuting bound

First take real scalars $H_i=h_i\ge0$. Write $x_i=a+d_i$ with $\sum_i d_i=0$. Negating $x$ if necessary, assume $a\ge0$. A positive deviation cannot be canceled: $d_i+h_i(a+d_i)\ge d_i$ whenever $d_i\ge0$.

Let $p_i=\max(d_i,0)$ and $b_i=\max(-d_i,0)$. Unless all deviations vanish, at most $m-1$ of the $p_i$ are nonzero. Therefore

```math
\sum_i b_i^2\le\Big(\sum_i b_i\Big)^2
=\Big(\sum_i p_i\Big)^2\le(m-1)\sum_i p_i^2,
```

where the last step is Cauchy–Schwarz. Adding $\sum_i p_i^2$ bounds $\sum_i d_i^2$ by $m\sum_i(d_i+h_i(a+d_i))^2$. Equality holds with

```math
a=m,\quad d=(1,\ldots,1,-(m-1)),\quad h=(0,\ldots,0,m-1).
```

Indeed the last residual vanishes and the others are all $1$.

Apply the scalar argument separately to real and imaginary parts. Pairwise commuting Hermitian blocks admit a common orthonormal eigenbasis. In each coordinate the same scalar estimate applies, since averaging commutes with a common change of basis. Sum over the coordinates. The equality example embeds along any one coordinate, proving sharpness.

## A bound without commutation

The projections above approach a *singular* matrix. A different picture emerges near a positive scalar. Suppose $c>0$, $0\le\rho<1$, and $\|(H-cI)x\|\le\rho c\|x\|$. Then

```math
\|(H+\mu M)x\|^2\ge(1-\rho^2)(2c\mu+\mu^2)\|Mx\|^2.
```

Indeed, set $u=c\|x\|$ and $w=\|(cI+\mu M)x\|$. Orthogonality of the projection gives $\langle x,Mx\rangle=\|Mx\|^2$, hence $w^2-u^2=(2c\mu+\mu^2)\|Mx\|^2$. The triangle inequality bounds the residual norm below by $w-\rho u\ge0$. Now use

```math
(w-\rho u)^2=(1-\rho^2)(w^2-u^2)+(u-\rho w)^2.
```

In particular $\|H-cI\|_{\mathrm{op}}\le\rho c$ gives the bound for every $x$. Unlike a small commutator, this hypothesis controls the action on the common coordinate as well.

## Lean verification map

In [Proof.lean](Proof.lean), `BlockLower.Plane.counterexample` exhibits symmetric positive semidefinite linear maps on real pairs and a strict violation for every $t,\mu>0$ and any finite set of at least two blocks. It uses the Euclidean dot product and the actual block mean. `BlockLower.Plane.energy_identity` proves the exact quotient identity with denominators cleared. `BlockLower.Plane.square_counterexample` writes out both compositions in the original square-order comparison. `BlockLower.Plane.integer_example` and `BlockLower.Plane.projection_distance` verify the two-block calculation and the squared Frobenius distance.

`BlockLower.Plane.positive_definite_counterexample` proves strict failure in every dimension $2+k$ by adjoining $k$ coordinates and adding a common positive shift. Lean chooses the shift from the strict gap using `BlockLower.Plane.small_shift` and `BlockLower.Plane.shift_energy`. The specific choice $r^4$ and the spectral and limiting observations are derived in the text.

`BlockLower.scalar`, `BlockLower.sharp` and `BlockLower.complexScalar` prove the scalar bound, its equality example and the complex extension. `BlockLower.jointBasis` and `BlockLower.commuting` handle commuting operators on a finite-dimensional complex inner product space. `BlockLower.relative_bound` proves the last estimate in a real inner product space with $y=Mx$, $z=Hx$ and the hypothesis $\langle x,y\rangle=\|y\|^2$.

## Where the idea came from

The starting point was a two-block counterexample. Separating the mean from the deviations led to two complementary arguments: use the common coordinate to force cancellation in the plane, or keep the deviations of one sign to prevent cancellation on the line. A common eigenbasis transfers the second argument to commuting blocks.

## References

Nicole, [Find a uniform lower bound for a positive semidefinite matrix inequality](https://mathoverflow.net/questions/396612/find-a-uniform-lower-bound-for-a-positive-semidefinite-matrix-inequality), MathOverflow, 2021.
