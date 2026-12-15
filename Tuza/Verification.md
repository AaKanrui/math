# Proof guide and verification

[Overview](README.md) · [日本語](solution.ja.md)

## Reproduce

From this directory with Elan installed:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The toolchain is pinned to Lean 4.19.0 and the Mathlib revision is recorded in the lockfile. The final result uses the ordinary classical Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The finite local checks use kernel reduction. The mathematical theorem does not depend on a numerical solver or on output from the original exploratory scripts.

The main theorem is `Tuza.triangle_cover_bound` in [Final.lean](TuzaLean/Final.lean).

## Reading map

| Step | Where to look |
| --- | --- |
| Define the graph's two parameters and prove they are attained | [Graph](TuzaLean/Graph.lean), [Parameters](TuzaLean/Parameters.lean), [equivalence with Mathlib clique and edge deletion definitions](TuzaLean/CliqueBridge.lean) |
| Choose optimal packings and identify one-edge contacts | [Optimal](TuzaLean/Optimal.lean), [Exchange](TuzaLean/Exchange.lean), [CheckClassification](TuzaLean/CheckClassification.lean) |
| Build regional covers and preserve them through exchanges | [Regional](TuzaLean/Regional.lean), [MatchedSwap](TuzaLean/MatchedSwap.lean) |
| Repair the residual cover using the tripartite hypergraph theorem | [Ryser](TuzaLean/Ryser.lean), [ResidualBounds](TuzaLean/ResidualBounds.lean) |
| Show that charged positions do not require an extra opposite edge | [OppositeSaving](TuzaLean/OppositeSaving.lean) |
| Count the opposite edges and hinges in the page-switch cover | [PageCover](TuzaLean/PageCover.lean), [PageMissed](TuzaLean/PageMissed.lean), [PageHinges](TuzaLean/PageHinges.lean) |
| Classify exposed triangles and average the two-coloring selectors | [ColoringBound](TuzaLean/ColoringBound.lean), [InitialRules](TuzaLean/InitialRules.lean), [GroupRules](TuzaLean/GroupRules.lean) |
| Balance the coloring and residual estimates | [GroupedState](TuzaLean/GroupedState.lean), [Certificate](TuzaLean/Certificate.lean) |

The [English](SwitchNote.en.md) and [Japanese](SwitchNote.ja.md) switch notes explain why a charged position has only its spine occupied. The formal proof uses an incidence argument on a tight component rather than classifying the full path.

The starting packing and coloring framework is due to [Nguyen Minh Vuong](https://arxiv.org/abs/2612.12882v1). The regional analysis is related to [Song's regional estimate](https://hexagonmath.org/pdf/2612.00916v1). The tripartite hypergraph theorem is due to [Ron Aharoni](https://doi.org/10.1007/s004930170001); the proof used here is formalized in this package.
