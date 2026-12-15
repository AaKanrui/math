# Two polygons give counterexamples in every order from eight on

Let $A$ be the Gram matrix of $u_i=(1,z_i)\in\mathbb C^2$ and set

$$
p=\operatorname{per}A,\qquad F_{ij}=a_{ij}\operatorname{per}A(i\mid j).
$$

**Theorem.** For each $n\ge8$, put $m=n-4$ and take the following $n$ complex numbers:

$$
z_j=\tfrac12 e^{2\pi\mathrm i j/m}\quad (0\le j<m),\qquad
z_{m+k}=\sqrt{\frac{n-2}{3}}\,e^{\mathrm i(\pi/4+k\pi/2)}
\quad (0\le k<4).
$$

Then $A$ is Hermitian positive semidefinite of rank two, and $v_i=\overline{z_i}$ satisfies $v^*Fv>p\|v\|^2$.

The order-eight obstruction itself was found by [Drury (2018), §2](https://files.ele-math.com/articles/mia-21-37.pdf). See also [Eriksson (2026), §§3–5](https://airr.science/papers/ARR-2026-0XEYC4V6488M596J/versions/v2/) for rank-two factorizations, zero-padded roots of unity and Gaussian-integer examples. Here one polygon and a rotated square give a single choice of parameters for **every** order from eight on.

## A test using just two coefficients

The permanent has an exact expansion into squared moduli. Most of those terms drop out if we choose $z_j$ on regular polygons. To lower-bound the Rayleigh quotient, the opposite trick works: simply discard all but two nonnegative terms.

Write

$$
f(X)=\prod_i(1+z_i X)=\sum_k f_k X^k,\qquad
q_i(X)=\prod_{j\ne i}(1+z_jX)=\sum_k q_{ik}X^k .
$$

Expanding the factors $1+\overline{z_i}z_j$ in a permutation product,

$$
\begin{aligned}
p &=\sum_{k=0}^n k!(n-k)!\,|f_k|^2,\\
F_{ij} &=(1+\overline{z_i}z_j)
\sum_{k=0}^{n-1} k!(n-1-k)!\,\overline{q_{ik}}q_{jk}.
\end{aligned}
$$

Indeed, choosing the nonconstant term on a fixed set of $k$ rows and a fixed set of $k$ columns leaves $k!$ bijections between the chosen sets and $(n-k)!$ between their complements. The second formula applies the same count after deleting row $i$ and column $j$.

Put $T=\sum_i|z_i|^2=\|v\|^2$. Then

$$
v^*Fv=\sum_k k!(n-1-k)!\left(
\left|\sum_i q_{ik}v_i\right|^2+
\left|\sum_i z_i q_{ik}v_i\right|^2
\right).
$$

Both polygons are centered at zero. Hence $q_{i0}=1$ and $q_{i1}=-z_i$. The second square at $k=0$ and the first at $k=1$ are both $T^2$. Therefore

$$
\frac{v^*Fv}{\|v\|^2}\ge\big((n-1)!+(n-2)!\big)T
=n!\frac{T}{n-1}.
$$

It remains to show $p/n!<T/(n-1)$.

## Two squares at order eight

Put $a=1/4$ and $b=(n-2)/3$. These are the squared radii, so $T=ma+4b$. The generating polynomial is

$$
f(X)=\big(1-(-X/2)^m\big)(1+b^2X^4).
$$

When $m=4$, the two fourth-degree coefficients **subtract**: the relative rotation by $\pi/4$ matters. We get $f(X)=1+\tfrac{63}{16}X^4-\tfrac14 X^8$, so

$$
p=8!\left(1+\tfrac1{16}\right)+(4!)^2\left(\tfrac{63}{16}\right)^2
=\tfrac{207081}4 <51840=8!\,\tfrac97.
$$

For an integer check, double the first four spinors and set $w=2v$. The new spinors are the columns of

$$
\begin{pmatrix}
2&2&2&2&1&1&1&1\\
1&-1&\mathrm i&-\mathrm i&1+\mathrm i&1-\mathrm i&-1+\mathrm i&-1-\mathrm i
\end{pmatrix}.
$$

Here the columns have been reordered. Their rescaling multiplies $F$ and $p$ by $2^8$. In the displayed order $w=(1,-1,-\mathrm i,\mathrm i,2-2\mathrm i,2+2\mathrm i,-2-2\mathrm i,-2+2\mathrm i)^{\mathsf T}$. Direct summation gives

$$
p=13\,253\,184,\qquad \|w\|^2=36,\qquad
w^*Fw=482\,574\,336,\qquad w^*Fw-p\|w\|^2=5\,459\,712.
$$

The Rayleigh quotient divided by the permanent is $628352/621243>1$.

## Every order $n\ge9$

Now the four powers $0,4,m,n$ in $f$ are distinct. With $C=\binom n4$,

$$
\frac{p}{n!}=1+\frac{b^4}{C}+a^m\left(b^4+\frac1C\right).
$$

Since $(n-2)^2<n(n-3)$,

$$
\frac{b^4}{C}=\frac{8(n-2)^3}{27n(n-1)(n-3)}
<\frac{n-2}{3(n-1)}.
$$

The other term is at most $(b^4+1)/4^{n-4}$. It is less than $1/32$ at $n=9$ and decreases thereafter: the ratio of consecutive upper bounds is at most $(8/7)^4/4<1$. Finally,

$$
\frac{T}{n-1}-1-\frac{n-2}{3(n-1)}
=\frac{n-8}{4(n-1)}\ge\frac1{32}.
$$

Adding the strict inequalities proves the claim. The spinors have distinct slopes, so the Gram matrix has rank exactly two.

## Reproduction

Run `python3 -I verify_eight.py` in this folder. [The checker](verify_eight.py) constructs all entries of $F$ by summing the $8!$ Gaussian-integer permutation products. It also checks the numerical constants in the argument for $n\ge9$. The uniform proof is the inequality above, not the finite regression tests.

