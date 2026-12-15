# Bapat–Sunder for seven spinors

For a complex positive semidefinite matrix of order seven and rank at most two, the permanent is the largest eigenvalue of the matrix of entrywise permanental cofactors. A quartic test detects an eigenvalue crossing; two exact sum-of-squares certificates exclude it and identify when the largest eigenvalue can be repeated.

[Proof and verification instructions](solution.en.md) · [Trace check](verify_trace_seven.py) · [Quartic check](verify_seven.py) · [Integer arithmetic kernel](verify_kernel.cpp)

---

7次の複素半正定値行列で階数が高々2なら、各成分に対応するパーマネント小行列式を掛けた行列の最大固有値は、元の行列のパーマネントに等しい。固有値の交差を4次式で検出し、2つの平方和恒等式から最大固有値が重複する配置まで決定する。

[証明と検証手順](solution.ja.md) · [トレースの証明書](trace94.json) · [4次式の証明書](rank2_7.json) · [置換積との照合](compare_permanent.py)

