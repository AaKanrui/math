# The small orders of the Bapat–Sunder eigenvalue problem

For a Gram matrix $A=(u_i^*u_j)$ of vectors in $\mathbb C^2$, set

$$
p=\operatorname{per} A,\qquad F_{ij}=a_{ij}\operatorname{per} A(i\mid j).
$$

Here $A(i\mid j)$ deletes row $i$ and column $j$; the permanent of the empty matrix is one. The row sums of $F$ are $p$.

**Theorem.** In orders one through four, $\lambda_{\max}(F)=p$. If all $u_i\ne0$, then $p$ is simple except when two orthogonal complex lines contain all the vectors and both lines are occupied. In that case its multiplicity is two. If a vector is zero, $p=0$ and $F=0$.

This is a self-contained argument for rank at most two. A stronger result, permanent-on-top in order four without a rank restriction, is stated in [Lavi, Theorem 3.1](https://hexagonmath.org/pdf/2611.00429v1). We do not use it. The order-four proof below uses an exact integer certificate.

## A test for equality before a test for order

Normalize the vectors to unit length. This costs nothing because rescaling $u_i$ by $c_i$ multiplies every permutation product by $\prod_i |c_i|^2$. The permanent divided by $n!$ is the squared norm of the symmetrized tensor product of all the vectors, with symmetrization by averaging. This norm is positive: the corresponding product of nonzero linear forms is not the zero polynomial. Also $F$ is Hermitian. We can thus form

$$
B=\left.(F/p)\right|_{\mathbf 1^\perp}.
$$

For $u=(a,b)$ the Bloch vector $r=(2\Re(\bar a b),2\Im(\bar a b),|a|^2-|b|^2)$ belongs to the unit sphere. The dots $d_{ij}=r_i\cdot r_j$ equal $2|u_i^*u_j|^2-1$. Antipodes represent orthogonal complex lines. The matrices depend continuously on the Bloch vectors: each permutation product factors into traces of products of the projectors $u_i u_i^*$, taken along the cycles.

We will show $\det(I-B)>0$ whenever the Bloch vectors do not all lie on one line through the origin. Why is that enough? Fix two nonparallel Bloch vectors, move every other vector to the first, and then move the second to the first along a shortest arc. Until the endpoint the vectors are not collinear. At the endpoint $F/p$ is the all-ones matrix divided by $n$ and $B=0$. An eigenvalue could not have crossed 1 anywhere on this path. Hence every eigenvalue of $B$ is less than 1.

For collinear Bloch vectors, only permutations within the sign classes can contribute. Each occupied class of size $k$ gives a block of $F/p$ with every entry equal to $1/k$. This proves the multiplicity statement as well. Order one is immediate. In order two the other eigenvalue of $F$ is $1-|a_{12}|^2$ while $p=1+|a_{12}|^2$.

## Three vectors: a scalar argument

Reorder the three squared overlaps as $a\ge b\ge c$, and write

$$
S=a+b+c,\qquad U=ab+bc+ca,\qquad V=abc.
$$

For $z=a_{12}a_{23}a_{31}$ the condition $\det A=0$ gives $2\Re z=S-1$ and $|z|^2=V$. In particular $4V\ge(1-S)^2$. Also $S\ge3/4$ because $0\le\|\sum_i r_i\|^2=4S-3$.

Summing the six permutation products gives $p=2S$. On the diagonal $F$ has entries $1+a,1+b,1+c$ in some order. The three oriented off-diagonal entries along the cycle are $a+z,b+z,c+z$ in some order. Hence

$$
\operatorname{tr}F=3+S,\qquad
\operatorname{tr}(F^2)=3+5S^2-6U+6V .
$$

The second elementary symmetric function of $F$ is $((\operatorname{tr}F)^2-\operatorname{tr}(F^2))/2$. Removing the known eigenvalue $p$ yields

$$
p^2\det(I-B)=3p^2-2p\operatorname{tr}F+
\tfrac12\big((\operatorname{tr}F)^2-\operatorname{tr}(F^2)\big)
=3\big((1-S)(1-2S)+U-V\big).
$$

When $S\ge1$ both terms in the final parentheses are nonnegative. Equality forces $S=1$ and $U-V=a(b+c)+(1-a)bc=0$, so $(a,b,c)=(1,0,0)$, a collinear configuration.

Suppose $3/4\le S<1$. Then $V>0$ and $a<1$. We need $U-V>(1-S)(2S-1)$.

* If $a\ge(2S-1)^2$, then $U-V>a(b+c)\ge2\sqrt{aV}\ge(2S-1)(1-S)$.
* Otherwise $S/3\le a\le(2S-1)^2$. The concave function $t(S-t)$ has its minimum on this interval at an endpoint. At the first endpoint the excess over $(1-S)(2S-1)$ is $(4S-3)(5S-3)/9\ge0$. At the other endpoint the value is $(1-S)(2S-1)^2(4S-1)$, which is enough because $(2S-1)(4S-1)\ge1$. Again $U-V>a(S-a)$.

Thus the determinant is strictly positive outside the collinear case.

## Four vectors: the polynomial to certify

Let $P=8p$ and $D=8F$. Write $E_j$ for the sum of the principal minors of $D$ of order $j$, with $E_0=1$. Deleting the eigenvalue $P$ from the characteristic polynomial, or using $E_j(D)=E_j(PB)+P E_{j-1}(PB)$ for $j\ge1$, gives

$$
T=6P^4\det(I-B)=24P^4-18P^3 E_1+12P^2 E_2-6P E_3.
$$

In the formulas below $[ijk]=\det(r_i,r_j,r_k)$. With $k,l$ the labels other than $i,j$,

$$
\begin{aligned}
P&=60+20\sum_{i<j}d_{ij}+4\sum_{\{ij,kl\}} d_{ij}d_{kl},\\
D_{ii}&=24+8\sum_{a<b;\,a,b\ne i}d_{ab},\\
D_{ij}&=(12+4d_{kl})(1+d_{ij})+
4\sum_{a\in\{k,l\}} (d_{ia}+d_{ja}+\mathrm i[ija])\qquad(i\ne j).
\end{aligned}
$$

The last sum in $P$ runs over the three perfect matchings. For a derivation write $u_i u_i^*=(I+r_i\cdot\sigma)/2$ with the usual Pauli matrices. The normalized trace (half the trace) of two, three or four Pauli factors is respectively $d_{ij}$, $\mathrm i[ijk]$ or $d_{ij}d_{kl}-d_{ik}d_{jl}+d_{il}d_{jk}$. This follows by multiplying $(r\cdot\sigma)(s\cdot\sigma)=(r\cdot s)I+\mathrm i(r\times s)\cdot\sigma$. For $D_{ij}$ sum the six permutations sending $i$ to $j$: the transposition, the two transpositions together, the two three-cycles and the two four-cycles. Terms with opposite order of $k,l$ cancel the unwanted cross-pairings. The diagonal follows from the six permutations on the other three labels. Summing a row gives $P$.

A product of two scalar triples equals the determinant of the corresponding matrix of cross-dots. Odd numbers of triples contribute no real part. Thus $T$ is a polynomial in the six dots, of degree at most four at each vertex and invariant under relabelling.

## The certificate

Let $\mathcal A$ mean the average over all 24 permutations of the labels. Write $G=(d_{ij})$ with diagonal 1, so $\det G=0$. The file [rank2_4.json](rank2_4.json) gives a positive integer $s$, three integer matrices $H_b$, features $q_{bj}$, and integer coefficients of a polynomial $R$, for the identity

$$
sT=\mathcal A\left(\sum_b\sum_{j,k}(H_b)_{jk}\langle q_{bj},q_{bk}\rangle
+R\det G\right).
$$

The three blocks have orders $6,21,10$ as matrices. The features are respectively scalars, vectors, and symmetric trace-free dyads. Start with a dot monomial multiplied by $1$, $r_i$, or $U_{ij}=(r_i r_j^\mathsf T+r_j r_i^\mathsf T)/2-d_{ij}I/3$ with $i\le j$. Keep degree at most two at every label, counting the exposed vectors. Use the ordinary scalar and vector products, and six times the Frobenius product for dyads:

$$
6\operatorname{tr}(U_{ij}U_{kl})=3(d_{ik}d_{jl}+d_{il}d_{jk})-2d_{ij}d_{kl}.
$$

Group these features by permutations of the four labels, fixing the final label for the vector block only. Each atom is an orbit **sum**. Number the atoms from zero by first occurrence in lexicographic order of the exposed label tuple followed by the six exponents in the order $01,02,03,12,13,23$. Each `columns` entry is a list of atom indices paired with their coefficients. Each `H` stores a lower triangle row by row; `relations` stores the exponent vectors and coefficients of $R$.

[The verifier](verify_four.py) checks every matrix is positive definite by successive Schur complements. It compares the coefficients of all 61 orbit averages of the 641 labelled dot monomials, including the explicit $\det G$ multiple. Thus $T\ge0$.

For strictness, if $T=0$ every feature column vanishes. For the scalar block write $q_0,\ldots,q_5$ in storage order. The verifier also checks

$$
\det G-2q_3=\sum_{\{ij,kl\}}(1-d_{ij}^2)(1-d_{kl}^2).
$$

If no line contained three points, sorting by line and pairing positions $(1,3),(2,4)$ would give a positive term. So three points are $\pm e$. Orient $e$ so that two or three signs are positive. Write $x=e\cdot r$ for the fourth point. The verifier checks $q_1=x^2-1$ for two positive signs and $q_1=9(x^2-1)$ for three. Consequently $x^2=1$, as required.

## Reproduction

Use Python 3.9 or later with assertions enabled. The first command is the proof check. The second compares the formulas for $P,D$ with direct permutation products on Gaussian-integer inputs; it is a regression test only.

    python3 -I verify_four.py
    python3 -I compare_permanent.py
