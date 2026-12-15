# Rank-two Bapat-Sunder: order four

[Fourth moment](four.en.md) | [4x4](four.ja.md)

Run in this directory with Lean 4.19.0, Lake and git installed:

    lake exe cache get
    lake build Bapat.Four.Proof
    lake env lean Check.lean

Both theorems should report just propext, Classical.choice and Quot.sound.
The file manifest.txt lists the 73 project modules in dependency order.
This proof and the accompanying notes were produced with AI assistance.
