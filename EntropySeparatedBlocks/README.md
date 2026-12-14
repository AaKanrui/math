# Maximum entropy for sums with separated output blocks

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

Motivated by [Kovačević's entropy-maximization conjecture](https://arxiv.org/abs/2008.01138), this note determines the exact maximum entropy of $m\sum_{i=1}^r B_i+W$ over the Bernoulli biases and the law of an independent $W$ on a finite integer support. The support is arranged in singleton or adjacent-pair blocks in quotient coordinates, with disjoint output intervals within each residue class. Because the sum identifies which block produced it, the optimization separates into maximizing the entropy inside each block and allocating probability across blocks.

---

[Kovačević のエントロピー最大化予想](https://arxiv.org/abs/2008.01138)を背景に、独立なベルヌーイ和の $m$ 倍に独立な整数値確率変数 $W$ を足したときの最大エントロピーを求めます。$W$ の取りうる値を余りごとに分け、商の座標で単独点か連続する二点にまとめます。和の値から元の塊が分かるなら、塊の内部でエントロピーを最大にする問題と、塊どうしへ確率を配る問題を別々に解けます。
