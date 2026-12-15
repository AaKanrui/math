# Bapat–Sunder: Lean counterexamples in every order from eight

The theorem `BapatUpper.counterexample_of_eight_le` in `Bapat/Counterexamples.lean` constructs, for every $n\ge8$, an $n\times n$ complex Hermitian positive semidefinite matrix of rank at most two that violates the Bapat–Sunder eigenvalue bound. In the formalization, that bound is positive semidefiniteness of `per(A) I - F(A)`, where `F` is the entrywise permanental cofactor matrix. The order-eight witness is checked by exact Gaussian-integer arithmetic. At higher orders, the two-polygon construction gives a symbolic inequality.

This standalone project covers orders eight and higher. It was developed with AI and has not been externally peer-reviewed. See the [written proof](../../Exact/TwoPolygons/solution.en.md) for the mathematical construction.

---

8次以上のどの次数でも、階数2以下の複素半正定値行列に反例があることを Lean で証明する。8次はガウス整数で厳密に検証し、9次以上は二つの正多角形から一括で構成する。[証明の解説](../../Exact/TwoPolygons/solution.ja.md)

## Replay

Use Lean 4.19.0. The pinned mathlib revision and transitive package versions are specified in the project files. From the directory with `lakefile.toml`:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Bapat.Counterexamples
lake env lean Audit.lean
```

Dependency setup and the optional mathlib cache require network access on a new installation; once installed, the proof itself does not. The expected axiom list is `propext`, `Classical.choice`, and `Quot.sound`.
