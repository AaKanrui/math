# How tensor symmetrization changes a trace

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

In [MathOverflow #492380](https://mathoverflow.net/questions/492380/trace-inequality-for-symmetrized-tensor-products), Kris considers self-adjoint simple tensors $a,b$ acting on $(\mathbb C^k)^{\otimes N}$. Let $U_\pi$ permute the tensor factors and put

```math
S_N(x)=\frac1{N!}\sum_{\pi\in\mathfrak S_N}U_\pi x U_\pi^*.
```

Does $\operatorname{tr}(e^{S_N(a)}e^{S_N(b)})\le \operatorname{tr}(e^a e^b)$ always hold? Both traces are over the **full** tensor product.

## Theorem

The answer is **no**: for $k=N=2$ the two sides can be $586$ and $514$, respectively. More generally, replace the uniform average by $T(x)=\sum_\pi w_\pi U_\pi x U_\pi^*$ for any probability law $w$ on permutations. For each fixed $k,N\ge 2$, if the law gives positive mass to at least two permutations, then

```math
\frac{\operatorname{tr}(e^{T(a)} e^{T(b)})}{\operatorname{tr}(e^a e^b)}
```

has infimum zero and no finite upper bound even on **commuting positive definite simple tensors**. The ratio is always positive, since cyclicity writes each trace as the trace of a positive definite matrix. For a single permutation the ratio is one by unitary invariance.

## The idea: watch the top eigenspaces

Scale both inputs by $t$. The exponential rewards large eigenvalues, but a pair of eigenvalues contributes to the trace only if the corresponding eigenvectors overlap. Start with two matrices whose top eigenvectors are orthogonal. Averaging may lower the eigenvalues yet create a nonzero overlap between the two leading directions. The following example makes that trade exact.

## Proof, part 1: a four-dimensional calculation

Let $P=\operatorname{diag}(1,0)$, $Q=I-P$, and let $J$ be the $2\times 2$ all-ones matrix. Set

```math
A=2P\otimes J,\quad B=2Q\otimes J,\quad
a=(\log 4)A,\quad b=(\log 4)B.
```

Write $X=S_2(A)=P\otimes J+J\otimes P$ and $Y=S_2(B)=Q\otimes J+J\otimes Q$. In lexicographic order, use the column vectors

```math
\begin{aligned}
p&=(1,1,0,0)^T,& q&=(0,0,1,1)^T,\\
r&=(2,1,1,0)^T,& s&=(0,1,1,2)^T,& h&=(0,1,-1,0)^T.
\end{aligned}
```

Direct multiplication gives

```math
A=2pp^T,\quad B=2qq^T,\quad
2X=rr^T+hh^T,\quad 2Y=ss^T+hh^T.
```

The squared lengths of $p,q,r,s,h$ are $2,2,6,6,2$. We have $p^Tq=0$ and $r^Th=s^Th=0$, but $r^Ts=2$. Thus the leading eigenvalues drop from $4$ to $3$ while the squared overlap of the leading unit vectors rises from zero to $1/9$.

For an eigenvector $v$ of $M$ with eigenvalue $\lambda$, the corresponding term of $4^M-I$ is $(4^\lambda-1)vv^T/(v^Tv)$ in an orthogonal eigenbasis. Hence

```math
\begin{aligned}
2\cdot4^A &= 2I+255pp^T,&
2\cdot4^B &= 2I+255qq^T,\\
2\cdot4^X &= 2I+21rr^T+3hh^T,&
2\cdot4^Y &= 2I+21ss^T+3hh^T.
\end{aligned}
```

Using $\operatorname{tr}(vv^Tww^T)=(v^Tw)^2$ gives

```math
\begin{aligned}
\operatorname{tr}(4^A4^B)&=4+2\cdot255=514,\\
\operatorname{tr}(4^X4^Y)&=4+2(63+3)+63^2/9+3^2=586.
\end{aligned}
```

## Proof, part 2: exponential growth in every size

Choose a slot whose image under the random permutation takes at least two values. Such a slot exists because two permutations in the support differ somewhere. Number it first and let $p_j$ be the probability that it moves to position $j$.

Take a real symmetric positive definite matrix $R$ with strictly positive entries and row sums one, for example $(I+J_k)/(k+1)$ with $J_k$ all ones. Set $D=\operatorname{diag}(d_1,\ldots,d_k)$ with nonconstant entries $0<d_i<c$, and $E=cI-D$. For $t>0$ put

```math
a=tD\otimes R^{\otimes(N-1)},\qquad b=tE\otimes R^{\otimes(N-1)}.
```

These inputs are positive definite and commute. Since $R$ has top eigenvalue one by the row-sum bound and the constant eigenvector,

```math
\operatorname{tr}(e^ae^b)=\operatorname{tr}(e^{a+b})\le k^N e^{tc}.
```

Write $M_D=T(a)/t$ and $M_E=T(b)/t$. Denote their largest eigenvalues by $L,M$. To see why $L+M>c$, apply $M_D$ to the constant unit vector $u=k^{-N/2}\mathbf 1$. At a word $i=(i_1,\ldots,i_N)$, the result is $u_i\sum_j p_j d_{i_j}$. Under the uniform distribution on words, the $d_{i_j}$ are independent with common mean $\mu$ and variance $\sigma^2>0$. Thus, writing $v=\sigma^2\sum_j p_j^2$,

```math
u^TM_Du=\mu,\qquad u^TM_D^2u=\lVert M_Du\rVert^2=\mu^2+v.
```

The same formulas hold for $E$ with mean $c-\mu$ and unchanged variance. Since $M_D^2\preceq L M_D$ and $M_E^2\preceq M M_E$ by the spectral theorem,

```math
L+M\ge c+\gamma,\qquad \gamma=\frac{v}{\mu}+\frac{v}{c-\mu}>0.
```

It remains to show the leading directions overlap. The entries of $M_D$ are nonnegative, so taking coordinatewise absolute values of a real unit maximizer of its Rayleigh quotient gives another maximizer. This nonnegative top eigenvector is strictly positive: $M_D^2$ contains a cross term from two distinct positions of positive weight, with factors $DR,RD$ and $R^2$ elsewhere, all entrywise positive. Likewise $M_E$ has a strictly positive top unit eigenvector.

Take orthonormal eigenbases $(v_i),(w_j)$ starting with these vectors and write $\lambda_i,\eta_j$ for the eigenvalues. Then $\alpha=|v_1^T w_1|^2>0$ and

```math
\operatorname{tr}(e^{tM_D} e^{tM_E})
=\sum_{i,j} e^{t(\lambda_i+\eta_j)}|v_i^T w_j|^2
\ge \alpha e^{t(L+M)}.
```

The ratio is therefore at least $\alpha k^{-N} e^{t\gamma}$. For the original uniform average, $v=\sigma^2/N$.

## Proof, part 3: the other extreme

Keep the same slot and probabilities, but take $D=\operatorname{diag}(2,1,\ldots,1)$, $R=\operatorname{diag}(1,2,1,\ldots,1)$ and $a=b=tD\otimes R^{\otimes(N-1)}$. A given placement of $D$ has a unique maximizing word: a $1$ in that slot and a $2$ everywhere else. At every other word the entry is at most $t2^{N-1}$. Thus each diagonal entry of $T(a)$ is at most $t2^{N-1}(1+p_{\max})$, where $p_{\max}=\max_j p_j<1$. The denominator contains the term $e^{2t2^N}$, so the ratio is at most

```math
k^N\exp\big(-t2^N(1-p_{\max})\big)\longrightarrow 0.
```

## When the proposed inequality holds

Commutativity **after** averaging suffices. If $T(a)$ and $T(b)$ commute, then

```math
\operatorname{tr}(e^{T(a)} e^{T(b)})
=\operatorname{tr}(e^{T(a+b)})\le \operatorname{tr}(e^{a+b})
\le \operatorname{tr}(e^ae^b).
```

The first inequality follows by scalar Jensen in an eigenbasis of $T(a+b)$: each eigenvalue is an average of eigenvalues of $a+b$ with weights from $w_\pi$ and squared basis overlaps. Summing uses that the squared overlaps have column sums one. The last step is the [Golden–Thompson inequality](https://arxiv.org/abs/1408.2008). In particular, the hypothesis holds if every local factor of both tensors is diagonal in the same local basis.

## Lean verification map

In [Proof.lean](Proof.lean), under `TensorSymmetrization`:

- `Exact.counterexample` proves the negative answer directly over complex matrices. The inputs are Kronecker products; Lean proves positive semidefiniteness, commutativity and the strict inequality for the matrix exponential. `Exact.symm₂` averages a matrix with its simultaneous row and column reindexing by the swap of the two tensor slots.
- `Exact.exp_projector` evaluates the exponential of a scalar multiple of an idempotent from its power series. `Exact.trace_before` and `Exact.trace_after` give the exact traces $514$ and $586$.
- `weighted_variance` proves the second-moment identity for orthogonal centered coordinates of equal norm. Take $f_j(i)=k^{-N/2}(d_{i_j}-\mu)$.
- `spectral_gap` derives the strict gain from the two moment bounds. `exceeds_target` shows that the spectral estimates force the ratio above any $K\ge0$ once $t\ge Kk^N/(\alpha\gamma)$.

The arguments for arbitrary size use additional tensor and spectral facts proved in the text. The decreasing family and the sufficient condition for the inequality are also proved there.
