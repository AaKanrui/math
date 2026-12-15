# Bapat–Sunder: the rank-two threshold is eight

Let $A=(a_{ij})$ be a complex Hermitian positive semidefinite matrix, and let $A(i\mid j)$ denote the submatrix obtained by deleting row $i$ and column $j$. The matrix $F(A)$ with entries $a_{ij}\operatorname{per} A(i\mid j)$ has constant row sum $\operatorname{per} A$. The Bapat–Sunder eigenvalue question asks whether a larger eigenvalue can occur.

**At rank at most two, the smallest counterexample has order eight.** For every order from 1 through 7, $\lambda_{\max}(F(A))=\operatorname{per} A$. At every order from 8 onward, there is a counterexample.

| Order | Written proof and exact certificates | Lean 4 |
| --- | --- | --- |
| 1–3 | [Small orders](Exact/SmallOrders/solution.en.md) | |
| 4 | [Determinant certificate](Exact/SmallOrders/solution.en.md) | [Fourth-moment proof](Lean/OrderFour/README.md) |
| 5 | [Fourth-moment certificate](Exact/RankTwoBapatSunder/solution.en.md) | [Fourth-moment proof](Lean/OrderFive/README.md) |
| 6 | [Quartic certificate](Exact/RankTwoSix/solution.en.md) | |
| 7 | [Quartic certificate](Exact/RankTwoSeven/solution.en.md) | |
| ≥8 | [Two-polygon construction](Exact/TwoPolygons/solution.en.md) | [Counterexamples](Lean/OrderEightPlus/README.md) |

The argument is computer-assisted. In orders 6 and 7, the written proofs reduce the inequality to identities and positivity tests verified in exact integer arithmetic, not numerical sampling. Those two orders are not formalized end to end here. The Lean projects for orders 4, 5 and ≥8 are independent, require Lean 4.19.0, and contain their own build and axiom-check instructions. For the exact certificates, see the [reproduction guide](Exact/README.md) and run `python3 -I verify_all.py` in `Exact/`.

[Drury (2018)](https://files.ele-math.com/articles/mia-21-37.pdf) already supplied a rank-two counterexample of order eight. The lower-order result rules out smaller counterexamples at this rank; it does not address arbitrary rank or the permanent-on-top conjecture. These results, certificates, and Lean proofs were developed with AI. They have not been externally peer-reviewed.

---

複素エルミート半正定値行列 $A=(a_{ij})$ を考える。$a_{ij}$ に、第 $i$ 行と第 $j$ 列を除いた小行列のパーマネントを掛けて並べると、行列 $F(A)$ ができる。各行の和は $\operatorname{per} A$ に等しい。この値より大きな固有値が現れるか、というのがここで扱う Bapat–Sunder の問題である。

**階数が2以下なら、最小の反例は8次である。** 1〜7次では $\lambda_{\max}(F(A))=\operatorname{per} A$ が成り立ち、8次以上ではどの次数にも反例がある。

| 次数 | 証明と厳密計算 | Lean 4 |
| --- | --- | --- |
| 1〜3 | [低次の場合](Exact/SmallOrders/solution.ja.md) | |
| 4 | [行列式による証明](Exact/SmallOrders/solution.ja.md) | [4乗和の評価による証明](Lean/OrderFour/four.ja.md) |
| 5 | [4乗和の評価による証明](Exact/RankTwoBapatSunder/solution.ja.md) | [形式化の解説](Lean/OrderFive/solution.ja.md) |
| 6 | [4次式の符号による証明](Exact/RankTwoSix/solution.ja.md) | |
| 7 | [4次式の符号による証明](Exact/RankTwoSeven/solution.ja.md) | |
| 8以上 | [二つの正多角形による構成](Exact/TwoPolygons/solution.ja.md) | [反例の形式化](Lean/OrderEightPlus/README.md) |

6・7次の証明では、本文で問題を恒等式と正値性の検査に帰着させ、検査を整数演算で行う。浮動小数点の近似で確かめたものではない。この2つの次数については、ここでは Lean による一気通貫の形式化を行っていない。証明書の再検証は `Exact/` で `python3 -I verify_all.py` を実行する。環境の準備は[再現手順](Exact/README.md)を参照。

8次の反例は [Drury（2018）](https://files.ele-math.com/articles/mia-21-37.pdf) が示した。ここで明らかにしたのは、階数を2以下に限ると、より小さい反例は存在しないということ。階数3以上や、permanent-on-top 予想は対象外である。成果・証明書・形式化には AI を用いた。外部査読は受けていない。
