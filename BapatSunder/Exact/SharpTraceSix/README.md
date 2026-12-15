# Six spinors: a sharp trace estimate

For a complex positive semidefinite Gram matrix of order six and rank at most two, the trace of the permanental cofactor matrix is at most $18/5$ times the permanent. A regular octahedron attains equality. This controls the sum, not the maximum, of the remaining eigenvalues.

[Proof](solution.en.md) · [Integer certificate and verifier](verify_trace_six.py) · [Independent permutation check](compare_permanent.py)

---

6本の複素2次元ベクトルから作るパーマネント余因子行列のトレースには、元のパーマネントの $18/5$ 倍という最良上界がある。等号を与えるのはブロッホ球上の正八面体。これは固有値の和の評価であり、最大固有値の問題とは異なる。

[証明](solution.ja.md)

    python3 -I verify_trace_six.py
    python3 -I compare_permanent.py
