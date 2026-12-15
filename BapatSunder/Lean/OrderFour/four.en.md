# Four vectors: the fourth moment

Let $A$ be a complex $4\times4$ positive semidefinite matrix of rank at most two,
$p=\operatorname{per}(A)$, and $F_{ij}=a_{ij}\operatorname{per}(A(i\mid j))$,
where $A(i\mid j)$ deletes row $i$ and column $j$. Then

$$
\operatorname{tr}(F^4)\le 2p^4,\qquad \lambda_{\max}(F)=p.
$$

Why the factor two? Every row of $F$ sums to $p$, so the all-ones vector
already accounts for $p^4$ in the trace. The bound leaves at most another
$p^4$ for all three other eigenvalues combined, measured by their fourth
powers. Since $F$ is Hermitian and positive semidefinite, none can exceed $p$.
The constant is sharp: for two pairs of equal unit vectors on orthogonal
lines, $F$ has eigenvalues $p,p,0,0$.

## From spinors to a finite identity

Write $A$ as the Gram matrix of four vectors in $\mathbb C^2$. A zero
vector gives $F=0$ and $p=0$; otherwise normalizing the four vectors
scales $F$ and $p$ by the same positive factor. Represent the resulting
unit spinors by their Bloch vectors $r_i\in S^2$. Set $D=8F$ and $P=8p$.
This clears the denominators in the dot and scalar triple products.
For instance, if $a,b,c$ are the indices other than $i$, then

$$
D_{ii}=24+8(r_a\cdot r_b+r_a\cdot r_c+r_b\cdot r_c).
$$

Use $\operatorname{tr}(D^4)=\sum_{i,j}|(D^2)_{ij}|^2$ and average over
the 24 labelings. It suffices to certify that the average of

$$
2P^4-4|(D^2)_{00}|^2-12|(D^2)_{01}|^2
$$

is nonnegative. The two multiplicities count the diagonal and ordered
off-diagonal entries. Products of two triple products are determinants
of $3\times3$ dot-product matrices. The remaining monomials in the six
off-diagonal dot products fall into 61 permutation classes.

The certificate writes this average, after positive rescaling, as three
positive semidefinite forms plus a polynomial multiple of
$\det[(r_i\cdot r_j)_{i,j=0}^3]$. The determinant vanishes because the
four vectors live in three dimensions. The forms use scalar, vector and
symmetric traceless tensor features. Their positive definite cores have
sizes 5, 21 and 9, projected to 10, 30 and 16 features respectively.

## Lean

In `Bapat/Four/Proof.lean`, `Bapat.fourth_moment_four` proves the trace
inequality on the original matrix, and `Bapat.bound_four` proves that
$pI-F$ is positive semidefinite. `Core` and `Orbit` justify the reduction;
`Block0` through `Block2` verify the matrix congruences. `Closed` checks
the packed integer identity; `Track` bounds its coefficients so that
different monomials cannot cancel by carrying between digits. The proof
does not rely on the numerical search that found the certificate.
