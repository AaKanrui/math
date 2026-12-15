# The Bapat–Sunder eigenvalue question at order five

For a Hermitian positive semidefinite matrix $A$, set $p=\operatorname{per} A$ and $F_{ij}=a_{ij}\operatorname{per} A(i\mid j)$. Every row of $F$ sums to $p$. Is $p$ its largest eigenvalue?

**Yes at order five, provided $A$ has rank at most two.** In fact, [the Lean proof](Proof.lean) bounds the sum of the fourth powers of all four remaining eigenvalues by $p^4$.

[Proof and certificate](solution.en.md) · [Lean sources](Bapat/) · [How to check](#checking-the-proofs)

---

複素エルミート半正定値行列 $A$ のパーマネントを $p$ とする。第 $i$ 行と第 $j$ 列を除いた小行列のパーマネントに $a_{ij}$ を掛けて並べると、どの行の和も $p$ になる。では、この行列の最大固有値はいつも $p$ だろうか。

$A$ の階数が2以下なら、**5次では必ずそうなる**。しかも、残る固有値をすべて4乗して足しても $p^4$ を超えない。

[証明と平方和の検証](solution.ja.md) · [Lean の定理](Proof.lean)

## Checking the proofs

Use the pinned Lean 4.19.0 toolchain and mathlib revision. This is a standalone Lake project. From this directory:

```sh
lake exe cache get
lake env python3 replay.py
```

The second command checks the source manifest, then runs Lean on one file at a time in dependency order. It starts a fresh build, not a search for a certificate. The certificate is already in the Lean sources. The final module prints the axiom dependencies. The proof of the integer identity uses no axioms; the main results use only `propext`, `Classical.choice`, and `Quot.sound`. Alternatively, run `lake build Proof` on a machine with enough memory for parallel compilations.

The arguments and formalizations were developed with AI. The certificate is for order five.

証明と Lean による形式化には AI を使用した。ここで検証するのは階数2以下の5次の行列に対する不等式である。
