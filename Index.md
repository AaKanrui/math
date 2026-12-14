# Index / 目次

| Problem / 問題 | Solution | Lean |
|---|---|---|
| [Noncommutative trace](NoncommutativeTrace/README.md) | [English](NoncommutativeTrace/solution.en.md) [（日本語）](NoncommutativeTrace/solution.ja.md) | [Proof.lean](NoncommutativeTrace/Proof.lean) |
| [Weighted Johnson graph](WeightedJohnson/README.md) | [English](WeightedJohnson/solution.en.md) [（日本語）](WeightedJohnson/solution.ja.md) | [Proof.lean](WeightedJohnson/Proof.lean) |
| [Entropy of separated blocks](EntropySeparatedBlocks/README.md) | [English](EntropySeparatedBlocks/solution.en.md) [（日本語）](EntropySeparatedBlocks/solution.ja.md) | [Proof.lean](EntropySeparatedBlocks/Proof.lean) |

## Verify / 検証

Install [Lean via elan](https://lean-lang.org/install/manual/), then run from this directory:

    lake exe cache get
    lake build
    lake env lean Audit.lean

To check just one file, for example:

    lake env lean WeightedJohnson/Proof.lean

Verified with Lean 4.19.0 in the current layout. `Audit.lean` checked 143 project theorems and found no axioms beyond `propext`, `Classical.choice`, and `Quot.sound`.

現在の構成で Lean 4.19.0 のビルドを確認済みです。`Audit.lean` で143件の定理を検査し、`propext`、`Classical.choice`、`Quot.sound` 以外の公理への依存はありませんでした。
