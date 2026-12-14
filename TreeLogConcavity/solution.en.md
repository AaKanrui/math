# How badly can log-concavity fail in a tree?

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

Let $a_j$ count the independent sets of size $j$ in a graph: no two selected vertices may be adjacent. Log-concavity means $a_j^2\ge a_{j-1}a_{j+1}$. How many times can this fail in a tree? For a family of spherically symmetric trees, [Galvin, Question 3.2](https://arxiv.org/pdf/2502.10654#page=7) records the question prompted by Bencs’s examples. [Bautista-Ramos](https://arxiv.org/abs/2610.04172) proved that the number of failures in that family is unbounded.

The starting question here was how the number of failures grows if all degrees must be 1 or 3. The first example suggested a different question: **how large can a single failure be?** At rank 56 of the 94-vertex tree below, the ratio is only $27{,}295/27{,}225$. In the next tree it exceeds 55.

## Theorem

For $1\le j<\alpha$, where $\alpha$ is the largest size of an independent set, put $R_j=a_{j-1}a_{j+1}/a_j^2$. For every graph on $n$ vertices and $0\le k<\alpha$,

```math
\prod_{j=1}^{k}\max(1,R_j)\le \frac{\binom nk}{a_k}\le 2^n.
```

Conversely, for every $m\ge1$ there is a tree $T_m$ with degrees 1 and 3, order $N_m=30\cdot 2^m-26$ and independence number $\alpha_m=18\cdot 2^m-15$, such that

```math
R_{\alpha_m-1}\ge \frac{2^{(N_m+26)/30}}{81}.
```

Thus the sum of the positive parts of $\log_2 R_j$ is at most $n$ for every graph, and a single term can already have order $n$ along this sequence of trees. This controls the magnitude of failures; it leaves their maximum number under the degree restriction undetermined.

## A route into the proof

Suppose a rooted branch has just one maximum independent set, but forbidding its root costs one vertex and leaves $A$ ways to reach that smaller maximum. Attach three copies to a hub. Selecting the hub costs three vertices and gives one back. The $A^3$ choices therefore appear **two places below** the top, without contributing to the coefficient one place below it. If that intervening coefficient grows only linearly in $A$, the ratio grows at least linearly too.

## Proof: the universal bound

In any nonempty family closed under taking subsets, count pairs consisting of a set of size $j+1$ and a subset obtained by deleting one element. Each smaller set has at most $n-j$ extensions. Hence $(j+1)a_{j+1}\le(n-j)a_j$, so $q_j=a_j/\binom nj$ is nonincreasing. For $1\le j\le k$,

```math
R_j\le \frac{a_{j-1}}{a_j}\frac{n-j}{j+1}
\le \frac{a_{j-1}}{a_j}\frac{n-j+1}{j}
=\frac{q_{j-1}}{q_j}.
```

The right-hand side is at least one. Replacing each $R_j$ by $\max(1,R_j)$ and multiplying gives $q_0/q_k=1/q_k$. Independent sets form such a family.

## Proof: a tree with a large failure

Start with a single vertex $H_0$. To form $H_{m+1}$, give a new root two children. Give each child a copy of $H_m$ and a cherry (a vertex with two leaf children) as its two subtrees. For $T_m$, attach three copies of $H_m$ to a new hub. Every non-hub vertex has one parent and either zero or two children. Since $s_m=|H_m|$ satisfies $s_0=1$ and $s_{m+1}=2s_m+9$, we get $N_m=1+3s_m=30\cdot2^m-26$.

Count by *deficit*: in a family with maximum size $h$, each set of size $j$ contributes $z^{h-j}$. For $H_m$ write $g_m$ for this polynomial with the root free and $e_m$ with the root forbidden, each relative to its own maximum. The two maxima are $h_m$ and $h_m-1$, as we verify inductively. Initially $h_0=1$, $g_0=1+z$, $e_0=1$. For a cherry the two maxima are both 2, and the polynomials are $B=1+3z+z^2$ and $C=(1+z)^2$.

Consider one child of the new root. Omitting that child gives $g_m B$ and maximum $h_m+2$. Selecting it gives $e_m C$ with the **same** maximum: the selected child replaces the forbidden root of $H_m$. Now omitting the new root allows both choices at each child. Selecting the new root forces both children out and increases the maximum by one. Thus

```math
h_{m+1}=2h_m+5,\qquad
e_{m+1}=(g_mB+e_mC)^2,\qquad
g_{m+1}=(g_mB)^2+ze_{m+1}.
```

At the hub the two maxima are $3h_m$ and $1+3(h_m-1)$. Consequently $\alpha_m=3h_m=18\cdot2^m-15$ and the deficit polynomial is $F_m=g_m^3+z^2e_m^3$.

Since $g_m(0)=1$ by induction, setting $A_m=e_m(0)$ and $b_m=[z]g_m$ gives

```math
A_0=b_0=1,\qquad A_{m+1}=(1+A_m)^2,\qquad
b_{m+1}=A_{m+1}+2b_m+6.
```

The 6 comes from two copies of the linear term of $B$. We have $b_m\le3A_m$: check $m=0,1$ directly, then use $2b_m+6\le6(A_m+1)\le 2A_{m+1}$ for $A_m\ge4$. Repeated squaring from $A_1=4$ gives $A_m\ge4^{2^{m-1}}$ for $m\ge1$. The first three coefficients of $F_m$ are $1$, $3b_m$, and at least $A_m^3$. Hence

```math
R_{\alpha_m-1}\ge\frac{A_m^3}{9b_m^2}\ge\frac{A_m}{81}
\ge\frac{2^{2^m}}{81}.
```

For $m=2$ the coefficients are exactly $1,165,27{,}295$, so the difference $27{,}295-165^2$ is 70.

## The exponential rate for this family

Write $u_m=[z]e_m$ and $d_m=[z^2]g_m$. The two recurrences above give $u_0=d_0=0$ and

```math
\begin{aligned}
u_{m+1}&=2(1+A_m)(b_m+3+u_m+2A_m),\\
d_{m+1}&=2d_m+b_m^2+12b_m+11+u_{m+1}.
\end{aligned}
```

Divide by $A_{m+1}$. Since $b_m\le3A_m$, we get $u_{m+1}/A_{m+1}\le 2u_m/A_m+10$, hence $u_m/A_m\le10(2^m-1)$. Also $2A_m/A_{m+1}\le1/2$ and $b_m^2+12b_m+11\le18A_{m+1}$, so $d_m/A_m\le30\cdot2^m$ by induction. The recurrence for $b_m$ gives $b_m/A_m\to1$. Expanding $F_m$ now yields

```math
R_{\alpha_m-1}=\frac{A_m^3+3d_m+3b_m^2}{9b_m^2}\sim\frac{A_m}{9}.
```

Taking logarithms of the recurrence for $A_m$ shows that $2^{-m}\log_2 A_m$ is the sum of the first $m$ terms of $L=\sum_{j\ge0}2^{-j}\log_2(1+1/A_j)$. Since $A_j$ increases, the omitted tail multiplied by $2^m$ is at most $2\log_2(1+1/A_m)\to0$. Therefore

```math
R_{\alpha_m-1}\sim \frac19\,2^{L(N_m+26)/30}.
```

This is the rate of this construction. Whether another tree with the same degree restriction gives a larger exponential rate is a separate question.

## Lean verification map

[Proof.lean](Proof.lean) proves the cleared product bound for downward-closed Boolean families in `Research.Shadow.budget` and its graph version in `Research.Shadow.graph_budget`.

For the lower bound, `Research.TreeRatio.Actual.degree_three_family` uses Mathlib’s `SimpleGraph.IsTree`, `degree`, `indepNum` and `indepSetFinset`. It proves the degree restriction, order, independence number, positivity of the denominator and the exponential inequality for counts of independent vertex sets. The index in Lean is $m+1$, so its numerator factor $4^{2^m}$ is $2^{2^{m+1}}$ in the notation above.

The bridge is `Research.TreeRatio.Actual.count_eq`: it identifies each set of vertices with its Boolean mask. The lemmas `solves` and `exact_profile` in that namespace count those masks by splitting at a root and taking products across disjoint branches. `example_tree` verifies all three counts for the 94-vertex tree. The sharper asymptotic equivalent involving $L$ is proved in the text.

## Where the idea came from

The 94-vertex example came from counting the indices where log-concavity fails. Looking instead at the three leading coefficients isolated the contribution from the hub. The normalized counts $q_j$ then gave a way to compare the size of that one failure with all the failures in an arbitrary graph.
