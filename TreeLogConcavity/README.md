# How badly can log-concavity fail in a tree?

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

A tree on 94 vertices has 27,295 independent sets of size 55, just 165 of size 56, and one of size 57. The inequality $165^2\ge 27{,}295$ misses by only 70. Iterating the same construction makes the ratio $a_{k-1}a_{k+1}/a_k^2$ grow exponentially in the number of vertices, even though every degree is 1 or 3. Even in an arbitrary graph on $n$ vertices, the product of all ratios greater than one is at most $2^n$.

---

ある94頂点の木では、大きさ55の独立集合が27,295個、56なら165個、57なら1個ある。対数凹性が成り立つには $165^2$ があと70だけ足りない。ところが同じ構成を繰り返すと、各頂点の次数を1か3に限っても、比 $a_{k-1}a_{k+1}/a_k^2$ は頂点数に対して指数関数的に大きくなる。一方、任意の $n$ 頂点のグラフで、1を超える比だけをすべて掛け合わせても $2^n$ を超えない。
