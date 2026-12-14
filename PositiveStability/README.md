# Negative eigenvalues at arbitrarily small spectral radius

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

Does $s>\rho(A)$ force every eigenvalue of $(A^TA)^{-1}(sI-A^T)$ into the open right half-plane when $A$ is invertible and entrywise positive? [MathOverflow #239178](https://mathoverflow.net/questions/239178/showing-positive-stability-of-a-matrix-constructed-from-a-positive-matrix) has a negative answer. In dimension five, even with $\rho(A)/s$ arbitrarily small, the matrix can have two distinct negative real eigenvalues. Three determinant evaluations locate both of them.

---

すべての成分が正の正則行列 $A$ に対し、$s>\rho(A)$ なら $(A^TA)^{-1}(sI-A^T)$ の固有値の実部はすべて正になるか。[MathOverflow #239178](https://mathoverflow.net/questions/239178/showing-positive-stability-of-a-matrix-constructed-from-a-positive-matrix) のこの問いに、5 次の反例で答えます。$\rho(A)/s$ をどれだけ小さくしても、相異なる二つの負の実固有値を持たせられます。行列式を三点で計算するだけで、二つの固有値の位置を絞れます。
