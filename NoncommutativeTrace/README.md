# A spectral window for a noncommutative trace inequality

[English write-up](solution.en.md) · [（日本語）](solution.ja.md) · [Lean](Proof.lean) · [Index](../Index.md)

For positive semidefinite $A,B,C$ with $A+B=I$, $X=CAC$, and $Y=CBC$, [MathOverflow #431996](https://mathoverflow.net/questions/431996/a-matrix-inequality) asks whether $\operatorname{tr}(X^{1+s}B)\le\operatorname{tr}(XY^s)$ holds for $0<s<1$ without assuming commutativity. This note proves the inequality when the spectrum of $Y$ on $\operatorname{supp} C$ lies in $[m,M]$ with $m>0$ and $M/m\le97+56\sqrt{3}$. The cutoff is sharp for the scalar row comparison used in the proof. Lean proves the matrix theorem (`trace_inequality`) and the scalar obstruction (`row_test_failure`).

---

半正定値行列 $A,B,C$（$A+B=I$）と $X=CAC$、$Y=CBC$ に対し、可換性を仮定せず $0<s<1$ で $\operatorname{tr}(X^{1+s}B)\le\operatorname{tr}(XY^s)$ が成り立つかという [MathOverflow #431996](https://mathoverflow.net/questions/431996/a-matrix-inequality) の問いを扱います。$C$ の台に制限した $Y$ の固有値が $[m,M]$ に入り、$m>0$ と $M/m\le97+56\sqrt{3}$ を満たすとき、この不等式が成り立ちます。この境界は、証明で使う行ごとのスカラー評価について最良です。Lean では行列の定理（`trace_inequality`）と行評価の反例（`row_test_failure`）をともに検証しています。
