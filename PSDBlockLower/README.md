# A sharp bound for commuting blocks, and why near-commutation fails

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

Let $M$ subtract the mean of $m\ge2$ vectors. [MathOverflow #396612](https://mathoverflow.net/questions/396612/find-a-uniform-lower-bound-for-a-positive-semidefinite-matrix-inequality) asks whether $(H+\mu M)^2\succeq t\mu^2M^2$ holds uniformly over positive semidefinite block diagonal $H$. Pairwise commuting blocks give the sharp constant $t=1/m$. For $2\times2$ blocks and $\mu=1$, even rank-one projections converging to the same projection admit no positive uniform bound.

---

$m\ge2$ 個のベクトルからそれぞれ全体の平均を引く作用素を $M$ とします。[MathOverflow #396612](https://mathoverflow.net/questions/396612/find-a-uniform-lower-bound-for-a-positive-semidefinite-matrix-inequality) の問いは、半正定値ブロック対角行列 $H$ によらず $(H+\mu M)^2\succeq t\mu^2M^2$ を満たす定数 $t>0$ があるか、というものです。ブロック同士が可換なら最良定数は $1/m$。ところが $2\times2$ ブロックで $\mu=1$ とすると、各ブロックが同じ直線への直交射影にいくら近づいても、一様な正の下界は保証できません。
