# How tensor symmetrization changes a trace

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

Does averaging over tensor permutations decrease $\operatorname{tr}(e^a e^b)$? In [MathOverflow #492380](https://mathoverflow.net/questions/492380/trace-inequality-for-symmetrized-tensor-products), the proposed inequality already fails for two factors of size two: the trace rises from $514$ to $586$. In every fixed local dimension and tensor order at least two, the ratio can approach zero or grow without bound, even for commuting positive definite inputs.

---

テンソルの因子を並べ替えて平均すると、$\operatorname{tr}(e^a e^b)$ は小さくなるか。[MathOverflow #492380](https://mathoverflow.net/questions/492380/trace-inequality-for-symmetrized-tensor-products) のこの問いには、$2\times 2$ 行列どうしのテンソル積ですでに反例が得られます。平均するとトレースは $514$ から $586$ に増えます。各因子の次元と因子の数をそれぞれ $2$ 以上に固定しても、可換な正定値テンソルの選び方次第で、平均後と平均前の比をいくらでも小さく、またいくらでも大きくできます。
