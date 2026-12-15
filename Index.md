# Index / 目次

| Problem / 問題 | Solution | Lean |
|---|---|---|
| [Noncommutative trace](NoncommutativeTrace/README.md) | [English](NoncommutativeTrace/solution.en.md) [（日本語）](NoncommutativeTrace/solution.ja.md) | [Proof.lean](NoncommutativeTrace/Proof.lean) |
| [Weighted Johnson graph](WeightedJohnson/README.md) | [English](WeightedJohnson/solution.en.md) [（日本語）](WeightedJohnson/solution.ja.md) | [Proof.lean](WeightedJohnson/Proof.lean) |
| [Entropy of separated blocks](EntropySeparatedBlocks/README.md) | [English](EntropySeparatedBlocks/solution.en.md) [（日本語）](EntropySeparatedBlocks/solution.ja.md) | [Proof.lean](EntropySeparatedBlocks/Proof.lean) |
| [A chord inequality for the permanent](PermanentChord/README.md) | [English](PermanentChord/solution.en.md) [（日本語）](PermanentChord/solution.ja.md) | [Proof.lean](PermanentChord/Proof.lean) |
| [A lower bound for positive semidefinite blocks](PSDBlockLower/README.md) | [English](PSDBlockLower/solution.en.md) [（日本語）](PSDBlockLower/solution.ja.md) | [Proof.lean](PSDBlockLower/Proof.lean) |
| [Pauli norm and ordered diagonals](PauliNorm/README.md) | [English](PauliNorm/solution.en.md) [（日本語）](PauliNorm/solution.ja.md) | [Proof.lean](PauliNorm/Proof.lean) |
| [Tensor symmetrization and trace inequalities](TensorSymmetrization/README.md) | [English](TensorSymmetrization/solution.en.md) [（日本語）](TensorSymmetrization/solution.ja.md) | [Proof.lean](TensorSymmetrization/Proof.lean) |
| [Positive stability and a spectral counterexample](PositiveStability/README.md) | [English](PositiveStability/solution.en.md) [（日本語）](PositiveStability/solution.ja.md) | [Proof.lean](PositiveStability/Proof.lean) |
| [Log-concavity of tree independence polynomials](TreeLogConcavity/README.md) | [English](TreeLogConcavity/solution.en.md) [（日本語）](TreeLogConcavity/solution.ja.md) | [Proof.lean](TreeLogConcavity/Proof.lean) |

## Standalone Lean project / 独立した Lean プロジェクト

- [Triangle covers and packings: the 624/235 bound](Tuza/README.md) · [（日本語）](Tuza/solution.ja.md) · [Lean proof and verification](Tuza/Verification.md)

The Tuza project has its own `lake build` and `Audit.lean` in `Tuza/`. Tuza の検証は `Tuza/` で行います。

## Computer-assisted research notes / 計算機援用の研究ノート

- [The Bapat–Sunder rank-two threshold](BapatSunder/README.md) · [Exact proof and reproduction / 厳密計算](BapatSunder/Exact/README.md) · Lean: [order 4](BapatSunder/Lean/OrderFour/README.md), [order 5](BapatSunder/Lean/OrderFive/README.md), [all orders ≥8](BapatSunder/Lean/OrderEightPlus/README.md)
- [Extending the Fourier pair in dimension 14](FourierMUB14/README.md) · [（日本語）](FourierMUB14/solution.ja.md) · [Reproduce / 再現](FourierMUB14/Verification.md)

These research notes are not part of the root Lean audit below. See their linked reproduction guides. 以下のリポジトリ直下の Lean 監査には含まれません。各リンク先に再現手順があります。

## Verify / 検証

Install [Lean via elan](https://lean-lang.org/install/manual/), then run from this directory:

    lake exe cache get
    lake build
    lake env lean Audit.lean

To check just one file, for example:

    lake env lean WeightedJohnson/Proof.lean

Verified with Lean 4.19.0 in the current layout. `Audit.lean` checked 927 project theorems and found no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

現在の構成で Lean 4.19.0 のビルドを確認済みです。`Audit.lean` で927件の定理を検査し、`propext`、`Classical.choice`、`Quot.sound` 以外の公理への依存はありませんでした。
