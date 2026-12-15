import TuzaLean.Final
import TuzaLean.CliqueBridge
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Check the precise release theorem as well as its transitive axiom dependencies. -/
example {V : Type*} [Finite V] (G : SimpleGraph V) :
    235 * Tuza.triangleCoverNumber G ≤ 624 * Tuza.trianglePackingNumber G :=
  Tuza.triangle_cover_bound G


/- The same conclusion using only Mathlib's graph definitions. -/
example {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
      (↑P : Set (Finset V)) ⊆ G.cliqueSet 3 ∧
      (↑P : Set (Finset V)).Pairwise (fun T U => (T ∩ U : Set V).Subsingleton) ∧
      (↑C : Set (Sym2 V)) ⊆ G.edgeSet ∧ (G.deleteEdges C).CliqueFree 3 ∧
      235 * C.card ≤ 624 * P.card :=
  (Tuza.bound_iff_clique_witnesses G 235 624).mp (Tuza.triangle_cover_bound G)

run_cmd do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let targets : List Name := [`Tuza.triangle_cover_bound, `Tuza.certificate_realization,
    `Tuza.bound_iff_clique_witnesses]
  for name in targets do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter (fun ax => !allowed.contains ax)
    unless unexpected.isEmpty do
      throwError "{name} uses unapproved axioms: {unexpected}"
    logInfo m!"{name}: only standard axioms: {axioms}"

#print axioms Tuza.triangle_cover_bound
