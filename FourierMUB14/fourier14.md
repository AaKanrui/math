# Beyond the Fourier pair in dimension fourteen: a sharp seven-ray bound

Let $I,F$ be the coordinate and ordinary Fourier bases in dimension $14$. Suppose we are given two or more nonempty sets of rays satisfying the following conditions.

* Every ray is unbiased to both $I$ and $F$.
* Within a set, distinct rays are orthogonal.
* Between different sets, every pair of rays is mutually unbiased.

**Theorem (computer-assisted).** There are at most **seven rays in total** and at most **three sets**. For two sets, the possible positive sizes are exactly those with sum at most seven. For three sets, the possible positive sizes, in decreasing order, are exactly those bounded componentwise by $(3,3,1)$.

In particular, four mutually unbiased bases containing $I,F$ do not exist. Even a third basis and a single ray unbiased to all three bases are impossible. This does not address four unrestricted bases. [Yang et al.](https://arxiv.org/abs/2611.21188) study the corresponding Fourier-pair question in dimension ten.

The proof first counts complex solutions with multiplicity by a hyperplane argument. Then 1,186 small rational boxes and their symmetry images account for every unit of that multiplicity. Exactly 78,288 of the resulting 8,464,344 distinct solutions are physical rays. The last step is a graph test on these rays. No edge is ruled out by a floating-point comparison.

## 1. Replaying the certificate

Keep assertions enabled. The verifier uses C++17 and standard Python 3.10 or newer. Its companion data file is [cyclic14.txt](cyclic14.txt) (SHA-256 `d38792505740831c7ab9f81e56f392667289e9c1d059aeeca0a54056d0952c0d`). Run

```sh
g++ -O3 -std=c++17 cyclic.cpp -o cyclic && ./cyclic
python3 -B exact14.py
```

The first command is justified in [the length calculation](cyclic14.md). Its independent nonmodular replacement is `g++ -O3 -std=c++17 cyclic_exact.cpp -o cyclic_exact && ./cyclic_exact`. The second command uses [exact14.py](exact14.py). Floating-point elimination only proposes approximate inverses. The residual, inverse, orbit and graph checks are all integer inequalities. The optional `--refine` mode for preparing centres is not part of the verification.

## 2. From cyclic roots to rays

Let $n=14$, $\omega$ a primitive $n$th root, $M_{ij}=\omega^{ij}$ and $F=M/\sqrt n$. Work in the projective torus with representative $q_0=1$, write $R q=(1/q_i)_i$, and take indices modulo $n$. The equations are

$$
 f_k(q)=\sum_{j=0}^{n-1}q_{j+k}/q_j=0\qquad (1\le k<n).
$$

By the [length calculation](cyclic14.md) these define a finite complex scheme of length 8,464,344. The equivalent equations
$(M q)_i(\overline M R q)_i=n$ show that its points with $|q_i|=1$ correspond exactly to common unbiased rays: the actual unit vector is $q/\sqrt n$. The bar here acts on the constant matrix only.

## 3. Isolating a simple solution

Use the submultiplicative complex norm $|a+ib|_1=|a|+|b|$, the maximum norm over coordinates, and the maximum absolute row sum over matrices, with this same absolute value. Write $L=10^{40}$. A data row gives 13 Gaussian integers divided by $L$, to which we prepend $Q_0=1$. Round each coordinate of $R Q$ on that same grid to obtain $W$; the error is at most $1/L$ per complex entry. Write $X=\sum|Q_i|_1$, $Y=\sum|W_i|_1$. The verifier checks $X,Y\le10^5$ and $XY\le10^9$.

Use the coordinates $q_i=Q_i(1+t_i)$ with $t_0=0$, and set $r=10^{-23}$. Write $f(t)$ for the lag vector in these coordinates. At $t=0$ use

$$
 \widetilde f_k=\sum_j Q_{j+k}W_j,\qquad
 \widetilde J_{ki}=Q_iW_{i-k}-Q_{i+k}W_i\quad(1\le k,i<n).
$$

The exact checks, for a matrix $B$ of Gaussian rationals of denominator $10^{15}$, are

$$
 \|\widetilde f\|\le10^{-31},\qquad \|B\|\le10^5,\qquad
 \|I-B\widetilde J\|\le 1/100.
$$

On $\|t\|\le r$ we have
$\|f(0)-\widetilde f\|\le X/L$ and $\|Df(t)-\widetilde J\|\le20rXY$.
Indeed, in a derivative row, a lag term contributes at most two entries. Relative to the exact entries at zero the first multiplier $(1+t_j)^{-1}$ differs from 1 by at most $2r$ and the second $(1+t_{j+k})(1+t_j)^{-2}$ by at most $5r$, by the geometric series. Thus a bound is $7rX(Y+n/L)+2X/L$, as claimed.

It follows that $t\mapsto t-Bf(t)$ has derivative norm below $0.011$ and displacement at the origin below $0.002r$. It maps the closed ball to itself, and contracts it to a unique fixed point of norm below $r/20$. Both $B$ and $Df$ at that point are invertible, so this is a simple solution of the cyclic system.

If all $|Q_i|^2$ differ from 1 by at most $10^{-28}$, reciprocal conjugation sends that solution into the same ball: the new relative coordinate is
$[|Q_i|^2(1+\overline t_i)]^{-1}-1$. It is again a solution and hence the same one. Therefore the solution is physical. In every other case the verifier finds a squared modulus differing from 1 by more than $10^{-4}$, excluding physicality.

## 4. Accounting for every root

Let $C$ denote complex conjugation, $J$ index reversal, and $P_{i,u,k}q$ the vector with entries $\omega^{kj}q_{i+uj}$, where $i,k$ range over residues and $u$ over their six units. All act on projective points. The checker enumerates the following 9,408 indexed words for each representative:

$$
 P_{i,u,k}\, C^c R^b M^a,\qquad a,b,c\in\{0,1\}.
$$

These are symmetries: the $P$ act by permuting or rescaling lags, $R$ reverses lags, $C$ conjugates them, and $M$ preserves the solution set because $R M=\overline M R$ projectively there, and $M^2=nJ$. Explicitly $(M^2 q)_i(\overline M R M q)_i=n$ using $R M q=\overline M R q/n$. The operations preserve physicality in both directions and act unitarily or antiunitarily on physical rays, since there $R=C$.

Each orbit member occurs equally often in this list. Left multiplication by any generator permutes the formal labels: the $P$ form a projective group normalized by $C,R,M$ (Fourier swaps shifts and modulations and inverts dilations), $R,C$ commute, $M C=J C M$, $M R=J R M$ and $M^2=J$ projectively. Thus left multiplication toggles the appropriate bit and permutes $P$ at fixed initial bits. This argument needs no faithfulness assumption.

The primitive root used for checking the labels is itself certified. The Gaussian rational $z$ in the code has positive real part and satisfies $|z^7+1|_1<10^{-38}$. In the ordinary Euclidean norm it lies within $10^{-5}$ of some seventh root of $-1$, by the product formula. Distinct such roots are at distance at least $2\sin(\pi/7)\ge4/7$, so all other factors have modulus greater than $1/2$. The closest root is within $64\cdot10^{-38}$, and is not $-1$, hence is primitive of order 14. The powers up to exponent 13, rounded to the grid of mesh $1/L$, are therefore within $10^{-32}$ of the true powers in the complex 1-norm.

Before applying $P$, form approximate pairs $(a,b)$ of a point and its reciprocal using $(Q,W)$ or the rounded pair $(M Q,\overline M W/n)$ with the approximate powers. Also allow interchanging the pair or conjugating both terms. For $(X',Y')=(X,Y)$, interchanged if the pair was swapped, these arrays are bounded coordinatewise by $3X',3Y'$, respectively, and differ from the exact arrays by at most $10rX',10rY'$. This follows by summing the coordinate errors in Section 3, allowing the power errors and rounding.

The normalized orbit coordinates, dropping coordinate 0, are computed as
$\omega^{kj}a_{i+uj}b_i$ using the approximate powers, **without a final rounding**. The error is at most $200rXY\le2\cdot10^{-12}$ in each coordinate. In the physical case we check $X,Y\le30$, making this at most $1.8\cdot10^{-18}$.

Consequently any exact equality between an orbit point and a normalized representative must pass the check of agreement within $10^{-9}$ in all coordinates, even including error in the representative itself. The code first uses binary search on the real part of coordinate 1, a necessary condition for that check, then tests all coordinates. No hits against a different representative occur. If there are $h$ hits against the starting representative, then $h$ is an **upper** bound on its true multiplicity in the list. Hence $9408/h$ is a lower bound on the corresponding orbit size. Summing the disjoint lower bounds gives

| Orbit size | Number of orbits | Physical orbits |
|---:|---:|---:|
| 84 | 1 | 1 |
| 196 | 3 | 2 |
| 392 | 2 | 1 |
| 588 | 8 | 3 |
| 784 | 4 | 2 |
| 1,176 | 33 | 13 |
| 1,568 | 2 | 0 |
| 2,352 | 77 | 13 |
| 4,704 | 362 | 6 |
| 9,408 | 694 | 0 |
| **Total orbits** | **1,186** | **41** |

Weighting the middle column by the first gives **8,464,344**, the entire complex length. Thus every lower bound is attained, no solution is missing, and all solutions are simple. The physical count is **78,288**.

## 5. Upper bounds from a finite graph

First, turn the 9,408 approximations in each physical orbit list into a list without repeats. The key of an approximation is its vector of real and imaginary parts rounded to the $10^{-5}$ grid. In each component the verifier checks a distance greater than $5\cdot10^{-16}$ from the nearest rounding boundary, much larger than the error in Section 4. The same exact point always has the same key. For each physical orbit the number of keys agrees with the certified size. Therefore different points have different keys, and keeping one approximation per key misses nothing.

For each such approximation, round both parts of every complex coordinate on the finer grid with denominator $T=10^{14}$. The complex 1-norm error per coordinate is at most $2\cdot10^{-14}$. This also holds for the 41 original representatives rounded to the same grid. For two physical rays use the raw Hermitian product $z=\sum_j\overline q_j u_j$ before normalization by $n$. Its 1-norm error is less than $2\cdot10^{-12}$ by the triangle inequality (each true coordinate has norm at most 2), and the squared Euclidean modulus error is less than $10^{-9}$ since $|z|\le14$. The following are therefore necessary conditions on the computed value $\hat z$:

* Orthogonality: $|\hat z|_1\le10^{-9}$.
* Mutual unbiasedness: $\big||\hat z|^2-14\big|\le10^{-9}$.

All comparisons are made after clearing denominators. A spurious candidate edge in either graph is harmless for an upper bound.

Compare each of the 41 representatives to all 78,288 physical rays. For 38 representatives the candidate unbiased neighbourhood is empty. By symmetry the associated orbits cannot occur in any configuration with at least two nonempty additional sets. The other neighbourhoods give:

| Candidate neighbours | Maximum candidate orthogonality degree within them |
|---:|---:|
| 30 | 3 |
| 84 | 11 |
| 112 | 12 |

A fourth basis is already impossible: each of its 14 members would need 13 neighbours in that orthogonality graph.

For the sharp bound, keep the three remaining **entire orbits**, 1,260 rays in all, and construct the two candidate graphs on their union. The routine `constellations` enumerates all configurations, with no assumption on the number of sets. Within a set choose vertices in increasing index order; order the sets by their least vertex. At each stage:

1. $S$ contains candidates for extending the current set, orthogonal to all its members and unbiased to every earlier set.
2. $Y$ contains candidates for a new set, unbiased to all chosen vertices, above the current set's least index.
3. Appending $v$ to the current set retains larger vertices of $S$ orthogonal to $v$, and intersects $Y$ with the unbiased neighbours of $v$.
4. Starting a new set at $v\in Y$ takes the larger vertices of $Y$, split by the two neighbourhood tests against $v$. These become the new $S,Y$.

The initial state has no set, $S=\varnothing$, and all 1,260 vertices in $Y$. This exhausts all configurations, since sorting any of them as above gives a path of these choices. The possible pairs of positive sizes are bounded by $m_1+m_2\le7$. The only candidate triples in nonincreasing order are
$(1,1,1),(2,1,1),(2,2,1),(3,1,1),(3,2,1),(3,3,1)$.
No four-set candidate occurs. In particular, $(3,3,1)$ is allowed by the check but $(2,2,2)$ is not. To show that the candidate sizes really occur requires exact examples, not merely tolerance tests.

## 6. Why seven is attainable

By the Chinese remainder theorem we may use the Fourier basis for $\mathbb Z/2\times\mathbb Z/7$. Vectors below use unnormalized entries of modulus one. Let $D=\{1,2,4\}\subset\mathbb Z/7$, and choose a primitive seventh root $\xi$ so that

$$
 L_7=\sum_{j\in D}\xi^j=(-1+i\sqrt7)/2.
$$

Indeed $D,-D$ partition the nonzero residues and the six ordered nonzero differences of elements of $D$ occur once each. Thus $L_7+\overline L_7=-1$ and $|L_7|^2=2$, with the sign fixed by choosing $\xi$ or its inverse.

Put $d=(-3+i\sqrt7)/4$, $x_j=d$ for $j\in D$ and $x_j=1$ otherwise. The nonzero Fourier coefficients of $x$ have squared modulus $2|1-d|^2=7$ and hence so does the zeroth by Parseval. For $k\in\mathbb Z/7$ put

$$
 u_k=(1,-i)\otimes (\xi^{kj}x_j)_j,\qquad
 v_k=(1,-i)\otimes (\xi^{kj}\overline x_j)_j .
$$

Both families consist of common unbiased rays, pairwise orthogonal within each family. For $k\ne l$, their raw cross product has squared modulus
$4|1-d^2|^2|L_7|^2=4\cdot(7/4)\cdot2=14$.
Thus using the $u_k$ over a subset of the seven indices and the $v_l$ over its complement realizes every desired split.

## 7. A third set, of size one

Use $\{u_k:k\in D\}$ and $\{v_l:l\in -D\}$. To find a seventh ray unbiased to all six, use two blocks $E,V$, each constant on $D$ and on $-D$. Define

$$
 S=\frac{7+\sqrt{21}}4,\quad
 s,t=\frac S2\left(1\mp\sqrt{\frac{3-S}{S-1}}\right),\quad
 b=-\sqrt{s(2-s)},\qquad c=\sqrt{t(2-t)} .
$$

Here $0<s<t<2$, since $2.89<S<2.90$. We have
$3S^2=7(S-1)^2$, $s+t=S$, $st=S^2(S-2)/(2(S-1))$. It follows that
$3(s^2+t^2)=7(S-1)$ and $s^3(2-s)=t^3(2-t)$, so $sb+tc=0$.

Take $E_0=1$, $V_0=-i$, and for $j\in D$ set

$$
 E_j=1-s+ib,\qquad V_j=c+i(t-1),\qquad
 E_{-j}=\overline E_j,\qquad V_{-j}=-\overline V_j.
$$

All entries are unimodular. Under the seven-point transform with entries $\xi^{kj}$, the zeroth coefficients are $7-6s$ and $i(6t-7)$. Their squared moduli sum to 14. At $k\in \pm D$ the coefficients are $s\mp\sqrt7 b$ and $i(-t\pm\sqrt7 c)$. Their squared moduli sum to the same value for both signs because $sb+tc=0$; Parseval therefore gives 14 at every frequency. The first coefficient in each pair is real and the second purely imaginary. Hence adding or subtracting them gives squared modulus 14, exactly the full fourteen-point Fourier test for $g=(E,V)$.

Finally write $Z_j=E_j+iV_j$. Then $Z_0=2$, $Z_j=2-S+i(b+c)$ on $D$ and $Z_{-j}=\overline Z_j$. Since $d L_7=\overline L_7$, for $k\in D$ the raw product is

$$
 \langle g,u_k\rangle
 =2+d L_7\overline Z_1+\overline L_7 Z_1
 =2+2(2-S)\overline L_7 .
$$

For $l\in-D$ the product $\langle g,v_l\rangle$ is its conjugate. Their squared moduli equal
$S^2+7(2-S)^2=14$. This realizes $(3,3,1)$, and taking subsets realizes all smaller permitted triples. $\square$

## Consequence for perturbations

For the fixed coordinate basis, the same **upper bounds** hold in some open neighbourhood of the ordinary Fourier basis, including perturbations outside any given affine family. Otherwise, by compactness, a sequence of forbidden finite configurations would limit to one for the Fourier basis. Only finitely many minimal forbidden profiles are needed: two sets of total size eight; triples $(4,1,1)$ or $(2,2,2)$; and four singletons. This argument asserts neither a numerical radius nor persistence of the examples realizing equality.
