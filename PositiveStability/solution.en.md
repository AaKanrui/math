# Negative eigenvalues at arbitrarily small spectral radius

[日本語](solution.ja.md) · [Lean proof](Proof.lean)

## Original problem

In [MathOverflow #239178](https://mathoverflow.net/questions/239178/showing-positive-stability-of-a-matrix-constructed-from-a-positive-matrix), Gary asks: if $A$ is a nonsingular real matrix with strictly positive entries and $s>\rho(A)$, must

```math
B_s(A)=(A^TA)^{-1}(sI-A^T)
```

be positive stable, meaning that every eigenvalue has strictly positive real part? Here $\rho$ denotes the spectral radius. Positivity of $A$ is entrywise, not positive definiteness.

## Theorem

For every $s>0$ and every $r>0$, there is an invertible $5\times5$ matrix $A$ with strictly positive entries and $\rho(A)/s<\min(r,1)$ such that $B_s(A)$ has two real eigenvalues $\lambda_1,\lambda_2$ satisfying

```math
-\tfrac14 < s\lambda_2 < -\tfrac1{256} < s\lambda_1 < 0.
```

No lower bound on $s/\rho(A)$ can guarantee positive stability.

## The idea: take the limit before taking the inverse

A nilpotent matrix can have large entries but spectral radius zero. It looks like an ideal starting point, except that its inverse does not exist. Instead of studying $B_1$ directly, consider

```math
p_A(t)=\det(I-A^T+tA^TA).
```

For invertible $A$ this is $\det(A)^2\det(B_1(A)+tI)$. The determinant on the left still makes sense at a singular matrix. A sign change at positive arguments that survives a small perturbation gives a negative eigenvalue without requiring any estimate on the inverse.

## Proof for $s=1$

Let $J_d$ denote the $d\times d$ all-ones matrix. Set

```math
N=\begin{pmatrix}
0&16&0&0&0\\
0&0&0&0&0\\
0&0&0&0&0\\
16&0&32&0&0\\
0&32&16&0&0
\end{pmatrix},
\qquad A_e=N+e(I+J_5).
```

Since $N^3=0$, we have $p_N(0)=1$. For every $t$ the last two rows of $I-N^T+tN^TN$ are the last two rows of the identity. Thus

```math
p_N(1/256)=\det\begin{pmatrix}
2&0&2\\
-16&6&2\\
2&2&6
\end{pmatrix}=64-88=-24,
```

```math
p_N(1/4)=\det\begin{pmatrix}
65&0&128\\
-16&321&128\\
128&128&321
\end{pmatrix}=111297.
```

All three signs persist for every sufficiently small $e>0$. All entries of $A_e$ are then positive, and expansion gives

```math
\det A_e=2e^3(16-e)(8-3e)>0\qquad(0<e<1).
```

To see directly how small the spectrum can be made, put $u=\min(r,1)$ and choose the column vector

```math
v_1=1+16/u,\qquad v_2=v_3=1,\qquad
v_4=1+(16v_1+32)/u,\qquad v_5=1+48/u.
```

Then $uv-Nv=u\mathbf1$, so $A_ev<uv$ componentwise for small enough $e>0$. For a complex eigenpair $A_ex=zx$, choose $i$ maximizing $|x_i|/v_i$ and call this maximum $c>0$. We obtain

```math
|z|\,|x_i|\le\sum_j(A_e)_{ij}|x_j|
\le c(A_ev)_i<cu v_i=u|x_i|.
```

Hence $\rho(A_e)<u$. By the intermediate value theorem, $p_{A_e}$ has a zero $t_1$ in $(0,1/256)$ and another zero $t_2$ in $(1/256,1/4)$. Thus $-t_1$ and $-t_2$ are distinct negative real eigenvalues of $B_1(A_e)$.

## Any positive threshold

Replace $A_e$ by $A=sA_e$. This gives $\rho(A)/s=\rho(A_e)$, while

```math
B_s(sA_e)=(s^2A_e^TA_e)^{-1}s(I-A_e^T)=s^{-1}B_1(A_e).
```

The eigenvectors are unchanged, and $s\lambda_i=-t_i$ for $i=1,2$. This proves the theorem.

## Where the example came from

An earlier example used the same five nonzero positions in the sparse part, all with equal weights. Its obstruction came from a negative coefficient of a determinant polynomial. A negative coefficient alone does not imply that the polynomial has a positive real root. Giving the entries two different weights, $16$ and $32$, lets us evaluate the determinant at three points and locate positive roots in two disjoint intervals.

## Lean verification map

In [Proof.lean](Proof.lean), `MathResearch.PositiveStability.counterexample_at_threshold` proves the theorem for all $s,r>0$. It bounds every complex eigenvalue of the input via the coordinate eigenvector equation, then supplies nonzero real eigenvectors of the output for two distinct eigenvalues. The normalized case is `counterexample`; `rescale` gives the scaling identity. The proof uses `det_A` for invertibility, `left_endpoint`, `middle_endpoint` and `right_endpoint` for the three determinant values, and `modulus_lt` for the weighted maximum argument.
