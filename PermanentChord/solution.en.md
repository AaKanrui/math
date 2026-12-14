# A chord inequality for the permanent

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

Let $J$ be the $n\times n$ matrix with every entry equal to $1/n$. A doubly stochastic matrix $A$ has nonnegative entries and all row and column sums equal to one. For $n\ge 3$, the [Lih–Wang conjecture](https://doi.org/10.1515/spma-2024-0006) asks whether every such $A$ satisfies

```math
\operatorname{per}((1-u)J+uA)
\le (1-u)\operatorname{per}(J)+u\operatorname{per}(A),
\qquad 0\le u\le \tfrac12.
```

Here $u$ is the weight on $A$, so $u=1-t$ in the linked paper. Its Theorem 2.2 covers a restricted class in order six. The proof below applies in every order under a different structural hypothesis. It does not cover arbitrary doubly stochastic matrices, even in order six.

## Abstract

If the starting matrix and the increment are real positive semidefinite matrices, the permanent along the segment is a polynomial with nonnegative coefficients. This gives the chord bound on the entire segment, without assuming commutativity. A cubic example in order three shows both why the conjecture stops halfway and why one should distinguish a bound by the endpoint chord from convexity.

## Theorem

Let $C,D$ be real symmetric positive semidefinite matrices of the same order. Then

```math
\operatorname{per}(C+uD)\le
(1-u)\operatorname{per}(C)+u\operatorname{per}(C+D)
\qquad (0\le u\le 1).
```

In particular, if a real matrix $A$ has unit row and column sums and independent permutations of its rows and columns make it positive semidefinite, then the Lih–Wang bound holds for **all** $0\le u\le 1$. This conclusion also allows negative entries.

## A route into the proof

Start with a permutation matrix. Rearranging its columns turns it into $I$ and leaves $J$ alone. The segment now reads $J+u(I-J)$, a sum of two orthogonal projections with weights $1$ and $u$. Which part of this description matters?

A positive semidefinite matrix is a Gram matrix. Write the two matrices as $X^\top X$ and $Y^\top Y$. Stack $X$ above $Y$ and give the rows of $Y$ weight $u$. In the expansion of the permanent, choosing that group $r$ times produces $u^r$. The entries can have either sign, so the coefficient need not look positive. Summing over a second permutation turns each contribution into a square. Orthogonality between the two groups never enters.

## Proof

### Two permutation sums give a square

Let $V$ be a real array with rows indexed by a finite set $K$ and columns indexed by $[n]=\{1,\ldots,n\}$. For real weights $w_a$, set

```math
G_{ij}=\sum_{a\in K}w_a V_{ai}V_{aj},
\qquad
\operatorname{per}(G)=\sum_{\pi\in S_n}\prod_{i=1}^n G_{i,\pi(i)}.
```

For each fixed $\tau$, summing $\prod_i G_{\sigma(i),\tau(i)}$ over $\sigma$ gives the same permanent: reindex by $\sigma(i)$ and use $\pi=\tau\circ\sigma^{-1}$. Hence

```math
\begin{aligned}
n!\operatorname{per}(G)
&=\sum_{\sigma,\tau\in S_n}\prod_i G_{\sigma(i),\tau(i)}\\
&=\sum_{f:[n]\to K}
\left(\prod_i w_{f(i)}\right)
\left(\sum_{\sigma\in S_n}\prod_i V_{f(i),\sigma(i)}\right)^2.
\end{aligned}
```

The second line expands each factor using a row $f(i)$. Once $f$ is fixed, the two permutation sums are identical and independent. Repeated rows are allowed. Grouping assignments by their row counts gives the Gram case of the [permanental Cauchy–Binet formula, §5.3](https://par.nsf.gov/servlets/purl/10398940#page=14).

Write $C=X^\top X$ and $D=Y^\top Y$. Stack $X$ above $Y$ in $V$, giving the rows of $X$ weight one and those of $Y$ weight $u$. Now $G=C+uD$. The polynomial has the form $\sum_{r=0}^n a_r u^r$ with $a_r\ge0$, since the terms selecting $r$ rows from $Y$, counted with multiplicity, contribute squares divided by $n!$. The chord minus the polynomial is

```math
\sum_{r=2}^n a_r(u-u^r)\ge 0
\qquad (0\le u\le1).
```

### Centering the endpoint

Permuting rows and columns separately preserves the permanent and fixes $J$. Denote the resulting positive semidefinite matrix by $B$. Its line sums give $BJ=JB=J$, and $J^\top=J^2=J$. Thus

```math
B-J=(I-J)^\top B(I-J)\succeq0.
```

Apply the theorem with $C=J$ and $D=B-J$ and undo the permutations. The theorem requires the **increment** to be positive semidefinite. Knowing this only for the two endpoints would not justify the step.

## How far can the chord hold?

In order three take $A(s)=J+s(I-J)$. Its diagonal entries are $d=(1+2s)/3$ and its off-diagonal entries are $b=(1-s)/3$, so it is doubly stochastic exactly for $-1/2\le s\le1$. The identity, three transpositions and two cycles of length three give

```math
p(s)=\operatorname{per}(A(s))=d^3+3db^2+2b^3
=\frac29+\frac{s^2}3+\frac{4s^3}9.
```

Since $(1-u)J+uA(s)=A(us)$, the gap factors as

```math
(1-u)p(0)+up(s)-p(us)=\frac{u(1-u)s^2}{9}\bigl(3+4(1+u)s\bigr).
```

* **Fix $u$ in $(0,1)$.** The bracket is smallest at $s=-1/2$, where it equals $1-2u$. Thus the bound holds for every admissible $s$ exactly when $u\le1/2$. At $u=1$ equality is automatic.
* **Fix $s$.** The bound holds for every $u\in[0,1]$ exactly when $s\ge-3/8$. For negative $s$ the bracket decreases to $3+8s$ as $u$ tends to one. If $s<-3/8$, taking $u=-3/(8s)$ makes the bracket strictly negative at an interior point.

In particular, $s=-1/3$ gives a valid chord over the entire segment. Yet $q(u)=p(-u/3)$ fails the midpoint test:

```math
q(7/8)-\frac{q(3/4)+q(1)}2=\frac1{10368}>0.
```

The curve stays below the chord from zero to one but rises above the shorter chord from $3/4$ to one. A proof that insists on convexity would miss this example.

## Lean verification map

[Proof.lean](Proof.lean) uses Mathlib’s matrix permanent. In `Research.Permanent`, `sum_of_squares` proves the weighted identity, `gram_chord` compares each product of weights directly with its chord, and `psd_chord` passes to arbitrary real positive semidefinite matrices. The polynomial grouping above explains this comparison; Lean does not need coefficient extraction. The centering and permutation steps are `centered_psd` and `lih_wang_relabel`, the latter with $t=1-u$.

In `MathResearch.PermanentBoundary`, `permanent_ray` enumerates the six products, `chord_gap` factors the difference, and `uniform_ray_iff` and `full_chord_iff` establish the two thresholds. `gap_and_nonconvexity` combines the full chord bound and failure of convexity at $s=-1/3$.

## References

K.-W. Lih and E. T. H. Wang, *A convexity inequality on the permanent of doubly stochastic matrices*, Congressus Numerantium 36 (1982), 189–198. For the formulation and the earlier order-three result, see [Udayan and Somasundaram, §1](https://doi.org/10.1515/spma-2024-0006). For the Cauchy–Binet identity, see [Chabaud, Deshpande and Mehraban, Eq. (58)](https://par.nsf.gov/servlets/purl/10398940#page=14).
