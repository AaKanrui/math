# The 43,100 third bases for the Fourier pair in dimension 14

Keep the coordinate and Fourier bases fixed. Count bases as unordered sets of rays and do not quotient by global symmetries.

**Theorem (computer-assisted).** Exactly **43,100** orthonormal bases are unbiased to the fixed pair. In the Chinese remainder coordinates $\mathbb C^2\otimes\mathbb C^7$, 21,316 of them consist entirely of product rays and 21,784 consist entirely of nonproduct rays. None mix the two types.

This gives a census for a single additional basis, complementary to the [classification with two or more nonempty additional sets](fourier14.md). Run `python3 -B bases14.py` with assertions enabled after [the main checks](fourier14.md). The additional [verifier](bases14.py) uses the same data, isolation bounds, orbit and inner-product tests.

## 1. Four constructions through one ray

Write $(S q)_j=q_{j+1}$ and $(T q)_j=\omega^j q_j$, with $\omega$ primitive of order 14. For a common unbiased ray $q$, write its entries with modulus one. We have four orthogonal sets of fourteen such rays through $q$:

$$
 \{S^k q\}_{k=0}^{13},\quad \{T^k q\}_{k=0}^{13},\quad
 \{S^{2k}q,S^{2k}J_- q\}_{k=0}^6,\quad
 \{T^{2k}q,T^{2k}J_+ q\}_{k=0}^6,
$$

where $(J_\pm q)_j=(-1)^j\overline{q_{7\pm j}}$.
All operations preserve the common unbiased condition. The shifts are orthogonal by the lag equations and the modulations by unimodularity. In the third construction, cross terms cancel by pairing $j$ with $7-j-2a-2b$ in the inner product between $S^{2a}q$ and $S^{2b}J_-q$. The two indices have different parity. In the fourth they cancel by pairing $j$ with $j+7$.

Some constructions can coincide. The verifier retains a pairwise distinguishable subset by finding, for each pair of bases retained, a ray of one distinct from every ray of the other. For proportional vectors $v,w$ all cross differences $v_jw_0-w_jv_0$ vanish. Applying the rounding bounds of [Section 5](fourier14.md) and allowing one extra multiplication by a rounded Fourier power, each computed coordinate used here has complex 1-norm error at most $10^{-13}$. Thus cross differences larger than $10^{-9}$ in that norm certify distinctness. Only lower bounds are inferred from this test.

## 2. Product rays

For $q_0=1$, being a product ray is equivalent to

$$
 q_{j+7}=(-1)^j q_7 q_j\qquad(0\le j<14).
$$

Indeed the displayed equations force $q_7=\pm i$ and give precisely the product of $(1,q_7)$ with a unimodular seven-vector, indexed by residue modulo seven. Conversely both factors of a product common unbiased ray must be unbiased to their respective coordinate and Fourier bases: the squared measurement amplitudes factor, so their marginals are uniform. The only possible two-vectors are $(1,\pm i)$.

We can test the equality **exactly** by the stabilizer computation. It means $T^7 S^7$ fixes $q$ projectively. On the representative centre $Q$, the maximum cross difference above is either below or equal to $10^{-12}$ or above $10^{-6}$. In the former case, dividing by $Q_7$ and using the certified power and reciprocal errors gives a hit within $10^{-9}$ in the orbit check. Here $|Q_7|^2$ is within $10^{-28}$ of one. Every such hit is genuine by exhaustion of the complex length in [Section 4](fourier14.md). In the latter case equality is impossible by the error bounds. The entire orbit has the same type: shifts, dilation, modulation, Fourier and conjugation preserve tensor factorization in the Chinese remainder coordinates.

There are $84+392+588=1,064$ product rays and hence 532 possible seven-dimensional factor rays. Each lifts with either sign. The even shifts and the even modulations give two candidate seven-dimensional bases through a factor ray, with the two-dimensional factor fixed. The distinctness test above gives a lower bound of one or two on the number of these bases through it. This lower bound obtained at one orbit representative applies throughout the orbit: every symmetry induces a symmetry of the seven-dimensional Fourier pair, allowing exchange of the bases. There are 84 product rays with lower bound one and 980 with lower bound two. Counting incidences and dividing by two signs and seven rays per basis gives at least

$$
 (84+2\cdot980)/14=146
$$

seven-dimensional third bases. For a given product ray, choose a seven-dimensional basis through its factor and **independently** any one of at least 146 bases with the opposite two-dimensional sign. This supplies lower bounds 146 and 292 on the number of completions through a product ray.

## 3. Matching upper bounds

For each of the 41 physical orbit representatives find all candidate orthogonal neighbours among all 78,288 certified rays. Inside each such set form the candidate orthogonality graph with the conservative test of [Section 5](fourier14.md). A basis containing the representative gives a 13-clique there. The verifier counts these by choosing vertices in increasing order, intersecting with the neighbours after each choice, and pruning if fewer than the required number remain. Because orthogonality is preserved by the symmetry group, this upper bound applies to every ray of the orbit.

On **every** orbit the clique upper bound agrees with the constructed lower bound. This yields the table

| Type | Bases through a ray | Number of rays |
|---|---:|---:|
| Product | 146 | 84 |
| Product | 292 | 980 |
| Nonproduct | 2 | 1,568 |
| Nonproduct | 3 | 784 |
| Nonproduct | 4 | 74,872 |

All lower-bound constructions use only rays of the same type. Their completeness therefore excludes a mixed basis. The two classes give $(146\cdot84+292\cdot980)/14=21,316$ and $(2\cdot1568+3\cdot784+4\cdot74872)/14=21,784$ bases respectively. This also forces the seven-dimensional count to be exactly 146, since every ordered pair of seven-dimensional bases lifts to a distinct product-ray basis. $\square$
