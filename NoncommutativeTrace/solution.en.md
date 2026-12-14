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

Let $e$ be a unit eigenvector of $X$ with eigenvalue $x$. Write $q=\langle e,Ye\rangle$ and $b=\langle e,Be\rangle$. The case $x=0$ contributes zero to both traces, so take $x>0$. Put

```math
w=ACe,\qquad c=\langle e,Ce\rangle,\qquad d=\operatorname{Re}\langle e,ACe\rangle.
```

We have $Cw=xe$ and $C^2=X+Y$. Apply Cauchy–Schwarz to the real bilinear forms $(u,v)\mapsto\operatorname{Re}\langle u,Pv\rangle$ for $P=I,C,A$, respectively:

```math
c^2\le x+q,\qquad x^2\le cxd,\qquad d^2\le (1-b)x.
```

Indeed, use the pairs $(e,Ce)$, $(e,w)$, and $(e,Ce)$; the middle estimate uses $\langle w,Cw\rangle=xd$. Since $x>0$, we get $x\le cd$ and then $x^2\le (x+q)(1-b)x$. Hence

```math
(x+q)b\le q.
```

No inverse of $C$ is needed. In an orthonormal eigenbasis $(v_j)$ of $Y$ with eigenvalues $y_j$, use weights $|\langle e,v_j\rangle|^2$. They sum to one. Any $v_j$ with $y_j$ outside the band lies in $\ker C$, since $Y$ vanishes there and its restriction to the orthogonal complement has spectrum in the band. Such a vector has zero weight because $Xv_j=0$ and $x>0$. Thus the associated random variable $y$ lies in $[m,M]$ almost surely, with mean $q\ge m>0$.

The two traces contribute $x^{1+s}b$ and $x\,\mathbb E[y^s]$ on this row. It therefore suffices to prove

```math
\frac{x^s q}{x+q}\le\mathbb E[y^s].
```

## Proof, part B: one interval works for every exponent

Divide $x,q,y$ by $m$ and enlarge the normalized interval to $[1,R]$, where

```math
R=(2+\sqrt3)^4=97+56\sqrt3,\qquad a=\tfrac12\log R,\qquad \cosh(a/2)=2.
```

Set $t=1-s$. The chord of $y^s$ on this interval gives $\mathbb E[y^s]\ge\alpha+\beta q$, with

```math
\alpha=\frac{R-R^s}{R-1}=\frac{e^{as}\sinh(at)}{\sinh a},\qquad
\beta=\frac{R^s-1}{R-1}=\frac{e^{-at}\sinh(as)}{\sinh a}.
```

Weighted AM–GM, applied to $x+q$ and then $\alpha+\beta q$, yields

```math
\frac{x^s q}{x+q}\le s^s t^t q^s,\qquad
\alpha+\beta q\ge\frac{\alpha^t\beta^s}{t^t s^s}\,q^s.
```

It suffices that $t\log\alpha+s\log\beta\ge2(s\log s+t\log t)$. Substitution cancels the exponential factors. Equivalently, we need

```math
D(s):=F(s)+F(1-s)-\log\sinh a\ge0,\qquad
F(u)=u\log\frac{\sinh(au)}{u^2},\quad F(0)=0.
```

The extension is continuous since $\sinh(au)/u\to a$ and $u\log u\to0$ as $u\downarrow0$. We have $D(1)=0$ and $D(1/2)=0$, the latter because $\sinh a=4\sinh(a/2)$. Symmetry gives $D'(1/2)=0$.

For $u>0$, set $z=au$. Differentiating four times and completing a square gives

```math
\begin{aligned}
-u^3\sinh^4 z\,F^{(4)}(u)
&=4z^2(z\cosh z-\sinh z)^2\\
&\quad+4\sinh^2 z\,(\sinh^2 z-z^2)+2z^4\ge0.
\end{aligned}
```

Here $\sinh z\ge z$. Thus $F'''$ is nonincreasing and $D'''(s)=F'''(s)-F'''(1-s)\le0$ for $1/2\le s<1$. In particular, $D''$ is nonincreasing there.

If $D(s)<0$ for some $1/2<s<1$, the mean value theorem on $[1/2,s]$ and $[s,1]$ gives $1/2<p<s<r<1$ with $D'(p)<0<D'(r)$. Applying it again on $[1/2,p]$ and $[p,r]$ gives a negative value of $D''$ followed by a positive one, a contradiction. Symmetry covers the other half. This proves the row comparison, and summing proves the theorem.

## Sharpness of the row test

Let $u=\sqrt m$, $v=\sqrt M$. Above the stated cutoff, $(u+v)^2>16uv$. Give $u^2,v^2$ probabilities $v/(u+v),u/(u+v)$, respectively. Then $q=uv$, and for $s=1/2$ and $x=q$,

```math
\mathbb E\sqrt y=\frac{2uv}{u+v}<\frac{\sqrt{uv}}{2}=\frac{\sqrt{x}\,q}{x+q}.
```

This disproves the scalar test, not the matrix inequality: no realization of the extremal scalar data by matrices is asserted.

## Lean verification map

[Proof.lean](Proof.lean) proves the full theorem as `trace_inequality`. `spow` defines spectral powers, and `SupportedBand` allows eigenvectors in the kernel of $C$ outside the band. `matrix_of_row_test` supplies the operator reduction. `window_all` and `row_test_sharp` establish the upper bound for all exponents; `row_test_failure` proves failure of the scalar test above it on two atoms. The original question without the spectral condition remains open in this work.

## Where the idea came from

The substitution $X=CAC$, $Y=CBC$, and $C=(X+Y)^{1/2}$ appears in [Joseph Van Name’s comments on the original question](https://mathoverflow.net/questions/431996/a-matrix-inequality). An earlier two-eigenvalue argument expanded in the eigenbases, applied weighted AM–GM, and used the fact that $y^s$ agrees with an affine function on two points. An initial cyclic-rearrangement error was later replaced by an operator-norm bound. Extending to arbitrary spectra led to optimizing the row comparison over endpoint mixtures. The exact threshold $97+56\sqrt3$ came first; the factor-16 all-exponent array bound was formalized in Lean afterward. The proof above uses a later simplification for formalization: three Cauchy–Schwarz bounds avoid matrix inversion, and combining the two logarithmic terms gives a direct fourth-derivative sign check.

## References

[MathOverflow 431996, “A matrix inequality”](https://mathoverflow.net/questions/431996/a-matrix-inequality) (problem statement).
