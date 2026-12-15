# Why the order-five fourth-moment bound fails at six

Fix $m\ge2$, put $n=m+1$ and $\zeta=\exp(2\pi i/m)$. Take one vector $(0,1)$ and the $m$ vectors $(1,t\zeta^j)$ for $0\le j<m$. Let $A$ be their Gram matrix, $p=\operatorname{per}(A)$ and $F_{ij}=a_{ij}\operatorname{per}(A(i\mid j))$. Row normalization does not affect $F/p$. Besides the eigenvalue 1 from the constant vector, its spectrum is

$$
\frac{1}{1+nt^{2m}}\left(1,\ \frac{n t^{2a}}{\binom{m-1}{a}}\ \ (1\le a<m)\right).
$$

Indeed, the product of all linear forms is $y(x^m-(-ty)^m)$. Deleting the $j$th circular factor leaves

$$
q_j=\sum_{b=0}^{m-1}(-t\zeta^j)^b x^{m-1-b}y^{b+1}.
$$

For a product of $d$ binary forms, the symmetrized tensor has squared norm equal to the sum of squared coefficients divided by $\binom d b$ at the monomial $x^{d-b}y^b$: each coefficient is shared equally among $\binom d b$ words. Thus $p=m!(1+nt^{2m})$. The circular block of $F$ has entries

$$
(1+t^2\zeta^{k-j})\sum_{b=0}^{m-1}(m-1-b)!(b+1)!\,t^{2b}\zeta^{b(k-j)}.
$$

Fourier mode $a$, $1\le a<m$, picks out exactly terms $b=a$ and $b=a-1$, yielding $m!n t^{2a}/\binom{m-1}{a}$. The coupling from the additional vector to each of the other $m$ vectors is the same: its diagonal entry is $m!(1+t^{2m})$, so the row sum fixes each off-diagonal entry at $m!t^{2m}$. On vectors constant within each group, the nonconstant eigenvalue of $F$ is therefore $p-nm!t^{2m}=m!$. This proves the formula.

For any real $0<\alpha<m$, the sum of the $\alpha$th powers of these nonconstant eigenvalues is at least

$$
\frac{1+(n/(m-1))^\alpha t^{2\alpha}}{(1+nt^{2m})^\alpha}>1
$$

for all sufficiently small $t>0$. In particular the exponent four is optimal in order five: no smaller positive exponent can replace 4. In order six, take $m=5$ and $t=1/4$. Then

$$
1+(3/2)^4/4^8-(1+6/4^{10})^4
=\frac{4107268016698294191}{75557863725914323419136}>0.
$$

This gives $\operatorname{tr}(F^4)>2p^4$, even though the displayed nonconstant eigenvalues are strictly smaller than 1. It is a counterexample to the **fourth-moment bound**, not the original eigenvalue inequality.
