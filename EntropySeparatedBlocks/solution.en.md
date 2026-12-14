# Maximum entropy for sums with separated output blocks

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

[Kovačević’s original conjecture](https://arxiv.org/abs/2008.01138) asks for the maximum of $H(X_1+\cdots+X_N)$ when the $X_i$ are independent and **all** their laws may vary on $\{0,\dots,m\}$. Is it always attained with $N-1$ fair endpoint coins on $\{0,m\}$ and one remaining variable that mixes the uniform endpoint law with the uniform interior law? For $m\ge2$, writing $h_j=H(\operatorname{Bin}(j,1/2))$ in nats, the proposed endpoint-mixture weight is

```math
w=\frac{e^{h_N}}{e^{h_N}+(m-1)e^{h_{N-1}}}.
```

The proposed maximum is the logarithm of the denominator. The unrestricted binary and ternary cases are known, as is $N=2$. When the alphabet is contiguous and only one summand has full support while the others are endpoint coins, optimizing the coin biases is already covered by Theorem 2.3(a) of Kovačević's paper (which allows two unrestricted summands for $N>2$). The theorem below gives a short proof of the one-free-summand case and extends it to separated, possibly noncontiguous supports.

## Abstract

We optimize the entropy of the sum of a scaled Bernoulli sum and an independent integer-valued variable. When the output identifies which singleton or pair produced it, the optimization separates into an entropy maximum inside each block and a choice of block masses. The coin biases are variables of the optimization; fairness emerges as a maximizer.

## Theorem

Fix integers $m\ge1$ and $r\ge0$ and a nonempty finite allowed support for $W\in\mathbb Z$. In each residue class modulo $m$, partition the allowed quotient values into $a$ singleton blocks and $b$ adjacent-pair blocks in total, such that their expansions by $\{0,\ldots,r\}$ are disjoint within that residue. Let $B_1,\ldots,B_r$ be independent Bernoulli variables, independent of $W$. Maximizing over every Bernoulli bias and every law of $W$ supported on the allowed set gives

```math
\max H\!\left(m\sum_i B_i+W\right)=\log\left(a e^{h_r}+b e^{h_{r+1}}\right),\qquad h_j=H(\operatorname{Bin}(j,1/2)).
```

Entropies use natural logarithms. Let $Z=a e^{h_r}+b e^{h_{r+1}}$. To attain the maximum, take all coins to be fair. Give each singleton block mass $e^{h_r}/Z$ and each pair block total mass $e^{h_{r+1}}/Z$, split equally between its two points.

## A route into the proof

Before writing an entropy derivative, look at the output modulo $m$. Adding $m$ times a sum of coins cannot change a residue. If distinct groups within the same residue sit more than $r$ apart in quotient coordinates, adding $\{0,\ldots,r\}$ never makes them collide, so the output reveals both the residue and the group that produced it.

The second choice is a Bernoulli-sum question. All coin biases can be optimized simultaneously because fairness gives the highest conditional entropy in every group. The first choice has a simple rule: a group with internal entropy $c$ is worth $e^c$ equiprobable outcomes in the entropy calculation, so allocate mass proportional to $e^c$. For example, with no other coins, a group of two outcomes gets twice the mass of a singleton, recovering the uniform distribution on the entire support.

## Proof

### Exact solvable class

Split the support of $W$ by residue modulo $m$ and read each fiber in quotient coordinates. Partition each fiber into singleton blocks and adjacent pairs. Require the output intervals obtained by adding $\{0,\ldots,r\}$ to distinct blocks in the same fiber to be disjoint. This holds if the gap between successive blocks in quotient coordinates is greater than $r$.

Put $Z=ae^{h_r}+be^{h_{r+1}}$, where $a,b$ count the respective block types and $h_j=H(\operatorname{Bin}(j,1/2))$. Every singleton gets mass $e^{h_r}/Z$ and every pair gets mass $e^{h_{r+1}}/Z$, split equally between its sites. All $r$ Bernoulli variables may be chosen fair. The contiguous support $\{0,\ldots,m\}$ has $a=m-1$ and $b=1$. Fairness is an optimal choice, not an imposed hypothesis.

For a concrete separation, take $m=3$, $r=1$, and allow $W$ to take $0,3,9,12$. All four values have residue zero. The quotient pairs $\{0,1\}$ and $\{3,4\}$ expand to $\{0,1,2\}$ and $\{3,4,5\}$, so the output identifies the pair even though the residue does not.

### Proof and exact loss decomposition

The output $Y=m\sum_i B_i+W$ identifies its block. Conditional on a singleton, its quotient is a translate of $S=\sum_i B_i$. Conditional on a pair of positive mass, it is a translate of $S+B'$, where $B'$ is an independent Bernoulli variable with success probability equal to the conditional upper-site mass. For zero-mass blocks, set the conditional entropy to zero; it only appears multiplied by the block mass. When $r=0$ the singleton conditional entropy is zero.

By the [Shepp–Olkin theorem, proved by Hillion and Johnson](https://arxiv.org/abs/1503.01570), the entropy of a Bernoulli sum is jointly concave in the success probabilities. Complementing all the probabilities reflects the sum without changing its entropy. Their midpoint is the all-fair vector, giving the simultaneously attainable caps $h_r$ and $h_{r+1}$ for the two block types.

Write $p_i$ for the block mass, $d_i$ for its actual conditional entropy, and $c_i$ for its cap. Set $q_i=e^{c_i}/Z$. The entropy chain rule gives $H(Y)=\sum_i p_i(d_i-\log p_i)$, with zero-mass terms set to zero. Therefore

```math
\log Z-H(Y)=D_{\mathrm{KL}}(p\Vert q)+\sum_i p_i(c_i-d_i).
```

Both terms are nonnegative, so every optimizer must allocate masses exactly as indicated and attain each conditional cap. With $p=q$, fair coins and equal splitting within each pair make both terms zero. The same identity bounds the divergence of the block masses, and each block's mass times its conditional-entropy shortfall, by the total deficit.

On a contiguous ternary alphabet, [Kovačević's ternary theorem](https://doi.org/10.1016/j.spl.2026.110867) allows every summand to take the interior value. The separated-block criterion here applies to larger alphabets and to noncontiguous supports.

## A direct proof of the coin bound

The maximum used above needs less than joint concavity. The following argument follows [Shepp and Olkin (1981), §§2–3](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Sum-of-idpt-bernoulli_rotated.pdf). We use a finite transfer and a tangent line instead of differentiating entropy at probability zero.

### Equalize biases at a fixed mean

Extend every count law $q$ by zero outside its support. It satisfies

```math
q_{i-1}q_{j+1}\le q_iq_j\qquad(i\le j).
```

This holds for a point mass. After convolution with a coin of bias $a$, substitute $(1-a)q_i+aq_{i-1}$ for $q_i$. The coefficients of $(1-a)^2$ and $a^2$ in the right side minus the left are nonnegative by induction. The mixed coefficient is $q_iq_{j-1}-q_{i-2}q_{j+1}$, also nonnegative by moving the two indices inward (once if $i=j$, twice otherwise).

Now replace two biases $p,t$ by $x,y\in(0,1)$ with $p+t=x+y$ and $\delta=xy-pt\ge0$. Let $q$ be the law of the other coins, and let $P,Q$ be the full laws before and after the replacement. Expanding the two convolutions gives, for every test function $f$,

```math
\sum_j(Q_j-P_j)f(j)=\delta\sum_i q_i\bigl(f(i)+f(i+2)-2f(i+1)\bigr).
```

Wherever $q_i>0$, all three cells $Q_i,Q_{i+1},Q_{i+2}$ are positive. Also $P$ vanishes wherever $Q$ vanishes. Bound $-z\log z$ by its tangent at each positive $Q_j$. Since the masses sum to one, the constant part of the derivative cancels and

```math
H(P)-H(Q)\le\sum_{j:Q_j>0}(Q_j-P_j)\log Q_j\le0.
```

For the last inequality use the test function $\log Q$ on the support, zero elsewhere, and the cross-product inequality for $Q$.

Let $m_0$ be the average bias. Unless all biases agree, pick $p<m_0<t$ and replace them by $m_0,p+t-m_0$. Both new biases are interior, and the product increases by $(m_0-p)(t-m_0)$. Set aside the coordinate now equal to $m_0$. The remaining average is unchanged. After finitely many steps the law is binomial with this same mean, and entropy has not decreased.

### Why the common bias is $1/2$

Once all the biases agree, the mean is still free. Write $X_j\sim\operatorname{Bin}(j,p)$ and split the success and failure terms as in [Shepp and Olkin (1981), §3, Theorem 4](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Sum-of-idpt-bernoulli_rotated.pdf#page=3):

```math
G_n(p)=\mathbb E\log(X_n!)-np\log p,\qquad
H(X_n)=G_n(p)+G_n(1-p)-\log(n!).
```

It suffices to show that $G_n$ is concave. Differentiating a binomial expectation replaces $f(k)$ by $f(k+1)-f(k)$, removes one trial and multiplies by the number of trials. For $f(k)=\log(k!)$ the first difference is just $\log(k+1)$. Thus for $n\ge2$ and $0<p<1$, with $K=X_{n-2}$,

```math
G_n''(p)=-\frac np+n(n-1)\mathbb E\log\left(1+\frac1{K+1}\right)
\le -\frac np+n(n-1)\mathbb E\frac1{K+1}\le0.
```

For the last step, multiplying the summand at $K=k$ by $(n-1)p$ turns it into $\Pr(X_{n-1}=k+1)$. These probabilities sum to at most one. The cases $n=0,1$ follow directly, and continuity includes both endpoints. Concavity now puts the average of $G_n(p)$ and $G_n(1-p)$ below or at $G_n(1/2)$.

### One base coin: an elementary alternative

For $r=1$ a shorter argument suffices to bound the entropy of two coins. Let $(a,b,c)$ be the probabilities of zero, one and two successes with independent biases $s,t$. Put $d=c-a=s+t-1$. Then $d^2/2-(1/2-b)=(s-t)^2/2\ge 0$. Compare this law with a binomial of parameter $1/2+d/4$, rather than with the fair binomial directly. The tangent inequality for $-x\log x$ gives

```math
H(a,b,c)\le (2-b)\log 2-
\bigl((1-d)\log(1-d/2)+(1+d)\log(1+d/2)\bigr).
```

Using $\log x\ge1-1/x$ bounds the parenthesis below by $2d^2/(4-d^2)\ge d^2/2$. This absorbs $(1/2-b)\log 2$, leaving $H(a,b,c)\le(3/2)\log 2=h_2$.

## Lean verification map

[Proof.lean](Proof.lean) represents the count of successes by `Research.Entropy.Count`: start at zero and convolve once per independent coin. A block has lower site $w_i$, mass $p_i$ and conditional upper-site probability $z_i$ (zero for a singleton). Its possible outputs are $w_i+mj$, with $0\le j\le r$ for a singleton and $0\le j\le r+1$ for a pair. `Layout.Separated` requires an equality of two such integers to force the same block. `Layout.convolution` expands the law on integers, `Layout.probability` checks its support, nonnegativity and total mass, and `Layout.decomposition` proves the entropy formula even for empty-mass blocks. The gap and equality criteria are `Research.EntropyBlocks.gap_identity` and `equality`.

The unconditional theorem is `Research.Entropy.Layout.separated_max`. It optimizes both the coin biases and the independent input law for arbitrary $r$, assuming the stated block separation. The intermediate `Layout.joint_max` uses two count-entropy bounds. Both are discharged by `count_bound`: `pair_transfer`, `equalize` and `fixed_mean` reduce to a binomial, then `Bias.G_concave`, `Bias.split_entropy` and `biased_bound` show that the fair bias suffices. This proves the required maximum, not the stronger joint concavity theorem. The elementary two-coin argument is also checked separately as `count_bound_two`.

## Where the idea came from

The residue-class decomposition and candidate optimizer go back to [Kovačević’s original paper (around Eq. (2.11))](https://arxiv.org/abs/2008.01138). An earlier calculation tested the candidate numerically on three four-valued variables, and a subsequent note isolated the optimization with one free summand. The version here keeps the residue decomposition while allowing multiple separated blocks within the same residue class, and expresses the gap to the maximum as two nonnegative terms.

## References

Erwan Hillion and Oliver Johnson, [A proof of the Shepp–Olkin entropy concavity conjecture](https://arxiv.org/abs/1503.01570), *Bernoulli* 23 (2017), 3638–3649. Mladen Kovačević, [Maximum entropy of sums of independent ternary random variables](https://doi.org/10.1016/j.spl.2026.110867), for the unrestricted ternary case.
