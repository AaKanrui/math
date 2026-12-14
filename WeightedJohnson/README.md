# Vector stability for the weighted Johnson graph

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

In [MathOverflow #501495](https://mathoverflow.net/questions/501495/on-the-largest-eigenvalue-of-a-certain-graph-laplacian), the Johnson-graph question asks which normalized product weights maximize the top eigenvalue on $k$-subsets of $\{1,\dots,n\}$. A vector whose Rayleigh quotient is close to the maximum $k(n-k)/n$ must be nearly constant after removing the phases of the weights. The optimal uniform stability constant is $1/n$ for $k=1$ or $k=n-1$; at other ranks its upper and lower bounds differ by a factor of $n/(n-1)$.

---

[MathOverflow #501495](https://mathoverflow.net/questions/501495/on-the-largest-eigenvalue-of-a-certain-graph-laplacian) では、$k$ 元部分集合でできた Johnson グラフの最大固有値を、どの重みが最大にするかを問うています。このノートでは、レイリー商が最大値 $k(n-k)/n$ に近いとき、重みの位相を除いたベクトルがどのくらい定数ベクトルに近いかを調べます。$k=1$ または $k=n-1$ なら最良定数は $1/n$ で、それ以外でも上下界の比は $n/(n-1)$ です。
