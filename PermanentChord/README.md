# A chord inequality for the permanent

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

When does the permanent stay below the line joining its endpoint values? A sum of squares gives the [Lih–Wang inequality](https://doi.org/10.1515/spma-2024-0006) on the entire segment from the flat matrix to any doubly stochastic matrix that becomes positive semidefinite after row and column permutations. A $3\times3$ example shows why a bound by this one chord is weaker than convexity.

---

行列を一方の端点からもう一方へ動かすとき、パーマネントのグラフは両端を結ぶ弦の下に収まるでしょうか。行と列を別々に並べ替えて半正定値にできる二重確率行列なら、[Lih–Wang 予想](https://doi.org/10.1515/spma-2024-0006)の不等式が線分全体で成り立つことを平方和で示します。さらに、一本の弦の下に収まっても凸とは限らないことを、3次行列の例で確かめます。
