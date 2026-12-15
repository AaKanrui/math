# Why eight? The Bapat–Sunder eigenvalue problem in complex rank two

For a positive semidefinite Hermitian matrix $A=(a_{ij})$, replace each entry by its product with the permanent of the complementary minor:

$$
F_{ij}=a_{ij}\operatorname{per} A(i\mid j).
$$

Every row of $F$ sums to $p=\operatorname{per} A$. If all entries were nonnegative, that would settle which eigenvalue is largest. Can the complex phases produce an eigenvalue **larger** than the common row sum?

**Threshold theorem.** Among matrices of rank at most two, this happens for the first time in order **eight**. For every $1\le n\le7$ one has $\lambda_{\max}(F)=p$. For every $n\ge8$ there is a rank-two example with $\lambda_{\max}(F)>p$.

Below the threshold, if every diagonal entry is positive, the top eigenvalue is simple unless the Gram vectors lie on two orthogonal complex lines with both occupied. In that case it has multiplicity two. A zero diagonal entry gives $F=0$.

[Drury (2018)](https://files.ele-math.com/articles/mia-21-37.pdf) already gave a complex rank-two counterexample of order eight. What matters for minimality is the **lower** side. The argument below does not settle ranks above two. It concerns the eigenvalue question, not permanent-on-top or the Hadamard-product inequality.

| Order | Main step |
|---|---|
| [1–4](SmallOrders/solution.en.md) | Detect a crossing by a determinant. At three use only the squared overlaps; at four use three positive definite blocks. |
| [5](RankTwoBapatSunder/solution.en.md) | Show $\operatorname{tr}(F^4)\le2p^4$. The known eigenvalue uses half this budget. |
| [6](RankTwoSix/solution.en.md) | The [fourth-moment test fails](FourthMomentObstruction.md). Use the [sharp trace bound](SharpTraceSix/solution.en.md) to lower the determinant test to degree four. |
| [7](RankTwoSeven/solution.en.md) | At a crossing two eigenvalues are already known. Divide them out and use a quartic sign test on the remaining five. |
| [8 and above](TwoPolygons/solution.en.md) | Take slopes on two regular polygons. Two terms in a sum of squares suffice to beat the row sum. |

This is an AI-generated computer-assisted proof. The finite certificates use integer arithmetic, not floating-point tolerances. The written arguments connect them to the theorem. This packet does not use Lean. For separate Lean proofs at orders 4, 5 and ≥8, see the [main project page](../README.md). No external peer review is claimed.

**Replay:** `python3 -I verify_all.py` on 64-bit Linux with Python 3.9+, g++ and the GMP development headers. The [driver](verify_all.py) checks [file hashes](SHA256SUMS), builds the order-seven helper in a temporary directory and runs all certificate checks. The order-seven quartic check takes several minutes. No optimizer is needed.

---

## 反例はなぜ8次からか

半正定値エルミート行列 $A$ を考える。各成分 $a_{ij}$ に、第 $i$ 行と第 $j$ 列を除いた行列のパーマネントを掛け、行列 $F$ を作る。どの行を足しても答えは $p=\operatorname{per} A$ なので、$p$ は必ず固有値になる。では、複素数の位相の影響で、行の和よりも大きい固有値が現れることはあるだろうか。

**定理。** 階数が高々2の場合、初めて反例が現れるのは **8次**。7次までは必ず $\lambda_{\max}(F)=p$ であり、8次以上ではどの次数にも $\lambda_{\max}(F)>p$ となる階数2の行列がある。

7次までで対角成分がすべて正なら、最大固有値が重複するのは、グラムベクトルが互いに直交する2本の複素直線上にあり、両方の直線が使われている場合に限る。重複度はこのとき2、それ以外では1。対角成分に零があれば $F=0$ である。

8次の反例そのものは [Drury（2018）](https://files.ele-math.com/articles/mia-21-37.pdf) による。最小性の決め手は、7次以下を一つずつ排除する側にある。対象は Bapat–Sunder の**固有値問題**であって、階数3以上の一般の場合や、アダマール積に関する別の予想を解決するものではない。

| 次数 | 証明の要点 |
|---|---|
| [1～4次](SmallOrders/solution.ja.md) | 固有値が等しくなる瞬間を行列式で検出する。3次では内積の絶対値の2乗、4次では3つの正定値行列を使う。 |
| [5次](RankTwoBapatSunder/solution.ja.md) | 固有値の4乗和が $2p^4$ 以下。既知の1個を除くと、残りをすべて足しても $p^4$ 以下になる。 |
| [6次](RankTwoSix/solution.ja.md) | 4乗和の評価は[ここで破れる](FourthMomentObstruction.md)。[トレースの最良上界](SharpTraceSix/solution.ja.md)を使って5次の行列式を4次式で抑える。 |
| [7次](RankTwoSeven/solution.ja.md) | 固有値が追いつく瞬間には2個の値が分かる。これらを取り除いた5個の基本対称式が満たす不等式と、4次式の符号を突き合わせる。 |
| [8次以上](TwoPolygons/solution.ja.md) | 2つの正多角形に沿って複素数を並べる。平方和のうち2項を取り出すだけで行の和を上回る。 |

AIによる計算機援用証明。証明書の検証では、数値誤差の許容幅を設けず整数演算を使う。検証する恒等式から結論に至る議論は各本文にある。この手順は Lean を使わない。4・5・8次以上の形式化は[プロジェクトの入口](../README.md)を参照。外部査読は受けていない。

**一括検証：** 64ビット Linux で Python 3.9 以降、g++、GMP の開発用ヘッダーを用意し、`python3 -I verify_all.py` を実行する。[検証用スクリプト](verify_all.py)が[ファイルのハッシュ](SHA256SUMS)を照合し、一時フォルダで7次の補助プログラムをコンパイルして全証明書を検証する。最も時間のかかる7次の4次式で数分が目安。最適化ソルバーは不要。
