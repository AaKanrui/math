# A sharp bound for the trace of the six-by-six permanental cofactor matrix

Let $A=(a_{ij})$ be a complex Hermitian positive semidefinite matrix of order six and rank at most two. Write $p=\operatorname{per} A$ and $F_{ij}=a_{ij}\operatorname{per} A(i\mid j)$, where the minor deletes row $i$ and column $j$.

**Theorem.** We have

$$
5\operatorname{tr} F\le18p.
$$

If all diagonal entries are positive, equality holds exactly when the normalized Gram vectors form three mutually unbiased orthonormal bases of $\mathbb C^2$. In Bloch coordinates, the six points are the vertices of a regular octahedron. If a diagonal entry vanishes then $p=0$ and $F=0$.

This is a **trace** estimate. Since $F\mathbf1=p\mathbf1$, it bounds the sum of the other five eigenvalues by $13p/5$. It does not, on its own, establish the [Bapat–Sunder eigenvalue inequality](https://files.ele-math.com/articles/mia-21-37.pdf). The proof below uses a finite integer certificate.

## From a permanent to matchings

Write $a_{ij}=u_i^*u_j$ for spinors $u_i$. A zero spinor makes every permutation product vanish. Otherwise normalizing all spinors divides $p$ and every entry of $F$ by the same positive factor. For a unit spinor $u=(a,b)$ write

$$
r(u)=(2\Re(\bar a b),2\Im(\bar a b),|a|^2-|b|^2).
$$

This is a unit vector, and $d_{ij}=r_i\cdot r_j=2|a_{ij}|^2-1$. Let $M_k(U)$ be the sum of $\prod_{\{i,j\}\in m}d_{ij}$ over all matchings $m$ of size $k$ on $U$, including $M_0=1$. With $s=|U|$,

$$
\operatorname{per} A[U]=\frac{(s+1)!}{2^s}\sum_{k=0}^{\lfloor s/2\rfloor}\frac{M_k(U)}{(2k+1)!!}.
$$

To see this, let $z=(\sqrt t,e^{i\theta}\sqrt{1-t})$ with $t$ uniform on $[0,1]$ and $\theta$ independently uniform on the circle. Expand the polynomial $\prod_{i\in U}(\bar a_i X+\bar b_i Y)=\sum_j c_j X^{s-j}Y^j$. Averaging its squared modulus at $z$ gives $\sum_j |c_j|^2(s-j)!j!/(s+1)!$ by phase cancellation and the beta integral. The numerator is the permanent: choosing the $j$ second components on each side leaves $j!(s-j)!$ compatible permutations. On the other hand $r(z)$ is uniform on $S^2$, and $|u_i^*z|^2=(1+r_i\cdot r(z))/2$. The even moments of a uniform sphere vector $x$ are sums over pairings divided by $(2k+1)!!$: polarize $\mathbb E(x\cdot y)^{2k}=\|y\|^{2k}/(2k+1)$ and use the $(2k-1)!!$ pairings. Odd moments vanish. This proves the formula.

On the full index set omit $U$ from $M_k$. Put $P=32p$ and $D=32\operatorname{tr}F$. The last formula and the six principal deletions give

$$
P=2520+840M_1+168M_2+24M_3,\qquad
D=4320+960M_1+96M_2.
$$

Opposite pairs of coordinate axes give $(M_1,M_2,M_3)=(-3,3,-1)$, hence $(p,\operatorname{tr}F)=(15,54)$. This explains the coefficient $18/5$. To prove it, multiply the proposed inequality by $P>0$; the result has degree at most two in each $r_i$. So it is natural to look for squares of expressions linear in each $r_i$ separately.

## The certificate

[verify_trace_six.py](verify_trace_six.py) uses only the Python standard library. Here is the exact identity it checks. Let $G=(d_{ij})$ with $d_{ii}=1$. Write $R$ for the sum of all 15 principal four-row minors of $G$ and the following 60 minors: for a three-set $B$ in increasing order, choose $i<j$ outside $B$ and take rows $(B,i)$ and columns $(B,j)$. All these minors vanish because $G$ has rank at most three.

For a distinguished vertex $a$ and an order $\ell\in\{0,1,2\}$ form a list of features. Expose $\ell$ distinct indices and take a matching on the remaining indices. Multiply its dot-product monomial by, respectively, $1$, $r_i$, or

$$
T_{ij}=\tfrac12(r_i r_j^\mathsf T+r_j r_i^\mathsf T)-d_{ij} I_3/3.
$$

Group and **sum** these features by the row number below, starting at zero; $k$ is the matching size.

* For $\ell=0$ the row is $k$.
* If $a$ is exposed, the row is $6-\ell+k$.
* Otherwise the row is $2k-1$ if the matching uses $a$, and $2k$ if it does not.

Call this list $f_{\ell,a}$. Use the integer matrices $U_\ell,H_\ell$ and positive integer $s$ stored at the head of the script. Set $q_{\ell,a}=U_\ell^\mathsf T f_{\ell,a}$. Use ordinary products, dot products, and six times Frobenius inner products in orders zero, one and two. In particular the last contraction equals $3d_{ir}d_{jt}+3d_{it}d_{jr}-2d_{ij}d_{rt}$ for $T_{ij},T_{rt}$. Then

$$
6sP(18P-5D)=17280\left(
\sum_{a,\ell}\sum_{b,c}(H_\ell)_{bc}
\langle q_{\ell,a,b},q_{\ell,a,c}\rangle-36sR\right).
$$

The checker expands both sides in **all 2,578 labelled monomials**, with no sampling and no numerical solver. Each symmetric matrix $H_\ell$ is positive definite: at each stage, for a block matrix with first entry $h$, first column below it $v$, and remaining principal submatrix $B$, the checker verifies $h>0$ and continues with $hB-vv^\mathsf T$. This proves the bound by the Schur complement.

## Equality

Positive definiteness forces the scalar block to vanish. Its three components are $M_1+M_2$, $1+M_3$, and $2+M_1-M_3$, hence $(M_1,M_2,M_3)=(-3,3,-1)$. Since $\|\sum_i r_i\|^2=6+2M_1=0$, all off-diagonal row sums of $G$ are $-1$. Put $T=\sum_{i<j}d_{ij}^2$. The sum of products over unordered pairs of adjacent edges is $(6-2T)/2$ by squaring the six row sums. Thus

$$
9=M_1^2=T+(6-2T)+2M_2=12-T,
$$

so $T=3$. Now $\operatorname{tr}G=6$ and $\operatorname{tr}G^2=6+2T=12$. Cauchy–Schwarz and rank at most three force the three nonzero eigenvalues to equal 2. Hence $G^2=2G$.

Fix an edge $ij$ and write $d=d_{ij}$. On the remaining four vertices the edge sum is $-1+d$ and the squared edge sum is $1+d^2$, by the row sums and diagonal of $G^2$. The sum of squared off-diagonal row sums there is

$$
\sum_{k\ne i,j}(-1-d_{ki}-d_{kj})^2=2-4d-2d^2,
$$

using $\sum_{k\ne i,j}d_{ki}d_{kj}=0$. Repeating the adjacent-pairs calculation gives $M_2(V\setminus\{i,j\})=d+2d^2$. Counting each perfect matching three times,

$$
-3=3M_3=\sum_{i<j}d_{ij}(d_{ij}+2d_{ij}^2)=3+2\sum_{i<j}d_{ij}^3.
$$

Therefore $\sum_{i<j}d_{ij}^2(1+d_{ij})=0$. Each term is nonnegative, so each off-diagonal entry is $0$ or $-1$. Each row contains exactly one $-1$. This is precisely the octahedron, whose equality was verified above.

## Reproduction

Run the following from this directory:

    python3 -I verify_trace_six.py
    python3 -I compare_permanent.py

The second script checks the permanent formula by direct permutation sums on integer spinors, including an octahedral configuration. It is a cross-check, not a substitute for the general proof. No Lean verification or external peer review is claimed.
