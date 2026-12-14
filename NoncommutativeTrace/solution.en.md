# A spectral window for a noncommutative trace inequality

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

[Gondolf’s MathOverflow question 431996](https://mathoverflow.net/questions/431996/a-matrix-inequality) asks whether, for any finite-dimensional positive semidefinite $A,B,C$ with $A+B=I$ and any $0<s<1$,

```math
\operatorname{tr}\big((CAC)^{1+s}B\big)\le\operatorname{tr}\big((CBC)^s CAC\big).
```

The original question imposes neither commutativity nor a spectral bound, and the discussion also raises a stronger version with an extra factor $s^s(1-s)^{1-s}$ on the right-hand side. Here we prove the unscaled inequality under the spectral-ratio hypothesis stated below.

## Abstract

Without assuming that the two matrices commute, we establish the trace inequality on a spectral interval with endpoint ratio at most $97+56\sqrt3$. The cutoff is optimal for the scalar row comparison used in the proof. The square-root case already identifies the constant; the remaining work shows that other exponents impose no tighter constraint on that comparison.

## Theorem

Let $A,B,C$ be finite-dimensional complex positive semidefinite operators with $A+B=I$. Set $X=CAC$ and $Y=CBC$. Suppose the spectrum of $Y$ restricted to $\operatorname{supp} C$ lies in $[m,M]$, with $m>0$ and $M/m\le97+56\sqrt3$. Then for every $0<s<1$,

```math
\operatorname{tr}(X^{1+s}B)\le\operatorname{tr}(XY^s).
```

The cutoff is sharp for the scalar row criterion used below.

## A route into the proof

Because $X$ and $Y$ need not share eigenvectors, work in an eigenbasis of $X$ alone, where $X^{1+s}$ acts as a scalar on each row. Expanding that eigenvector in a $Y$-eigenbasis defines a probability distribution on the spectrum of $Y$, and the matrix estimate below bounds the row’s $B$-entry by $q/(x+q)$, where $x$ is the $X$-eigenvalue and $q$ is the distribution’s mean. The problem then reduces to a scalar question: **among distributions on $[m,M]$ with mean $q$, which minimizes $\mathbb E y^s$?** An endpoint mixture does, which is what lets the argument handle arbitrarily many distinct eigenvalues at once.

Start with $s=1/2$. The square-root chord yields the answer using just AM–GM. This suggests testing whether the half exponent is the worst one. The fourth-derivative argument below is how to check that suspicion for the entire interval $0<s<1$.

### Preview: why the square root suggests the cutoff

For $s=1/2$, suppose $y\in[u^2,v^2]$ with $0<u\le v$. The chord gives $(u+v)\sqrt{y}\ge y+uv$. Averaging and using AM–GM gives

```math
 \mathbb E\sqrt{y}\ge\frac{q+uv}{u+v}\ge\frac{2\sqrt{uv}\sqrt q}{u+v}.
```

The largest possible $\sqrt{x}\,q/(x+q)$ is $\sqrt q/2$, attained at $x=q$. Thus $u+v\le4\sqrt{uv}$ suffices. In terms of $R=v^2/u^2$, this reads $R\le(2+\sqrt3)^4$.

## Proof, part A: turn operators into one-row inequalities

Compress to the support of $C$: the powers of $X$ and $Y$ vanish on its kernel, and only the compression of $B$ contributes. On a nonzero support, $C$ is invertible, $C^2=X+Y$ and $B=C^{-1}YC^{-1}$ (here $B$ denotes its compression).

For a unit $X$-eigenvector $e$ with eigenvalue $x$, set $q=\langle e,Ye\rangle$, $a=\langle e,Be\rangle$, and $r=\langle e,C^{-1}e\rangle$. In the spectral distribution of $C^2$ induced by $e$, Jensen applied to $t\mapsto t^{-1/2}$ gives $r\ge1/\sqrt{x+q}$. The $e$-diagonal entry of $C^{-1}(X+Y)C^{-1}=I$ gives $xr^2+a\le1$; all the other eigenvectors of $X$ contribute nonnegative terms. Therefore

```math
 (x+q)a\le q.
```

Now let $y$ denote a draw from the $Y$-spectrum with probabilities $|\langle e,v_j\rangle|^2$ in a $Y$-eigenbasis. The corresponding trace terms are $x^{1+s}a$ and $x\,\mathbb E y^s$, with $q=\mathbb E y$. A sufficient comparison, for each row, is $x^s q/(x+q)\le\mathbb E y^s$.

## Proof, part B: show the half exponent governs the full range

Assume the spectrum of the compressed $Y$ is contained in $[m,M]$, with $m>0$, and put $R=M/m$. On each row it is sufficient that

```math
\mathbb E[y^s]/q^s \ge s^s (1-s)^{1-s}.
```

The maximum of $x^s q/(x+q)$ over $x\ge0$ is the right-hand side times $q^s$: differentiate in $x/q$ to find the maximizer $x/q=s/(1-s)$.

Rescale $m$ to one. The case $R=1$ is immediate. For $R>1$, the concave chord bound reduces the minimum over laws on $[1,R]$ to minimizing $(\alpha+\beta q)/q^s$, where $\alpha=(R-R^s)/(R-1)$ and $\beta=(R^s-1)/(R-1)$. At each $q$, the endpoint mixture attains the chord. The minimizing mean is $q_*=s\alpha/((1-s)\beta)$. It lies in $[1,R]$ by weighted AM–GM: $sR+1-s\ge R^s$ and $(1-s)R+s\ge R^{1-s}$. The minimum is

```math
J(s)=\frac{1}{R-1}\left(\frac{R-R^s}{1-s}\right)^{1-s}\left(\frac{R^s-1}{s}\right)^s.
```

Write $a_0=(\log R)/2$ and $f(t)=t\log(\sinh(a_0t)/(a_0t))$, extended analytically at $t=0$. Then $D(s)=-\log J(s)=f(1)-f(s)-f(1-s)$. We show

```math
D(s)\le4s(1-s)D(1/2),\qquad D(1/2)=\log\cosh(a_0/2).
```

The derivative check below gives $f^{(4)}\le0$ and hence $D^{(4)}\ge0$. Set $d(z)=D((1-z)/2)$. This is even with $d^{(4)}\ge0$, so $d'''(z)\ge0$ and $d''$ increases for $0\le z\le1$. Since $d'(0)=0$, it follows that $zd''(z)-d'(z)\ge0$. Differentiating twice gives convexity of $w\mapsto d(\sqrt w)$, so its chord from zero to one bounds it above. Because $D(0)=0$, this gives the displayed inequality.

For the binary entropy $H(s)=-s\log s-(1-s)\log(1-s)$, the fourth derivative has the opposite sign. The same argument with the inequalities reversed gives $H(s)\ge4s(1-s)\log 2$, by continuity at the endpoints. Thus $D(s)\le H(s)$ for all $s$ whenever $\log\cosh((\log R)/4)\le\log2$, equivalently $R\le(2+\sqrt3)^4$.

For larger $R$, take $s=1/2$ and the endpoint mixture with $q=\sqrt R$. Then $J(1/2)<1/2$, and setting $x=q$ shows failure of the scalar sufficient criterion. This does not show that actual matrices saturate the harmonic bound and violate the inequality.

## Scope of the row test

The spectral condition $M/m\le 97+56\sqrt3$ on $\operatorname{supp} C$ is sharp for the row-by-row inequality $x^s q/(x+q)\le\mathbb E y^s$, which fails beyond that ratio for an endpoint mixture at $s=1/2$. This obstructs only the scalar reduction, not the matrix inequality itself: when $Y$ has only two distinct eigenvalues on $\operatorname{supp} C$, a separate matrix argument handles arbitrary spectral spread.

## Derivative check

To verify $f^{(4)}\le0$, write $g(z)=z\log(\sinh z/z)$. Differentiation gives

```math
-\tfrac12 g^{(4)}(z)z^3\sinh^4 z
=\sinh^4 z-2z^3\sinh(2z)+z^4\bigl(\cosh(2z)+2\bigr).
```

The expansion is even. Through degree six the coefficients vanish: at degrees four and six, respectively, their contributions are $1-4+3$ and $2/3-8/3+2$. For each degree $2n\ge8$, the coefficient from $z^4\cosh(2z)$ exceeds the magnitude of the negative contribution by the factor $(2n-3)/4>1$. The remaining term $\sinh^4 z$ has nonnegative coefficients. The expression is therefore positive for $z>0$. Scaling from $g$ to $f$ preserves the derivative sign.

## Lean verification map

[Proof.lean](Proof.lean): `bounded_spread16`, `half_spread`, `half_window_iff`, `half_window_obstruction`. These verify finite-array inequalities and the scalar obstruction only. The operator bridge and the all-exponent sharp-window proof are in the prose.

## Where the idea came from

The substitution $X=CAC$, $Y=CBC$, and $C=(X+Y)^{1/2}$ appears in [Joseph Van Name’s comments on the original question](https://mathoverflow.net/questions/431996/a-matrix-inequality). An earlier two-eigenvalue argument expanded in the eigenbases, applied weighted AM–GM, and used the fact that $y^s$ agrees with an affine function on two points. An initial cyclic-rearrangement error was later replaced by an operator-norm bound. Extending to arbitrary spectra led to optimizing the row comparison over endpoint mixtures. The exact threshold $97+56\sqrt3$ came first; the factor-16 all-exponent array bound was formalized in Lean afterward.

## References

[MathOverflow 431996, “A matrix inequality”](https://mathoverflow.net/questions/431996/a-matrix-inequality) (problem statement).
