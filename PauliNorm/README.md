# Sorting eigenvalues can increase the Pauli norm

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

Which eigenvector goes with which bit string? In [this question about the Pauli norm](https://quantumcomputing.stackexchange.com/q/40971), that choice matters. Sorting a four-qubit diagonal raises its norm from $5$ to $6$, even though the original order minimizes the norm over all unitary conjugations. A second construction gives distinct eigenvalues for every $n\ge 4$.

---

[パウリノルムの最小化問題](https://quantumcomputing.stackexchange.com/q/40971)では、固有ベクトルとビット列の対応が効いてきます。4 量子ビットの例では、もとの対角行列があらゆるユニタリ共役の中で最小値 $5$ を達成するのに、固有値を昇順に並べるだけでノルムは $6$ に増えます。固有値がすべて異なる例も、任意の $n\ge 4$ で構成できます。
