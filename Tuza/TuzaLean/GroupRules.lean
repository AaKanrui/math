import TuzaLean.GroupInduction
import TuzaLean.BlockRules
import TuzaLean.CheckClassification

/-! # A coloring-dependent selector for the remaining two-blue triangles -/

noncomputable section
namespace Tuza
open Finset Coloring FaceStats
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {gs : List (Sym2 V × Finset (Finset V))}

/-- Greedy grouping and the check-triangle classification discharge both
the cost and coverage obligations for the residual two-blue class. -/
theorem Optimal.group_rules (h : Optimal G O A P)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    ∃ r n, Rate G r n ∧
      n + 9 * gs.length ≤ 8 * (singleSources G O A P).card + (singles G O A P gs).card +
        (privateSingles G O A P gs).card + 2 * (privateHinges G O A P gs).card ∧
      ∀ χ W, G.IsNClique 3 W → Disjoint (edges G A) (triangleEdges G W) →
        TwoBlue G O W →
        (∀ f ∈ triangleEdges G W, f ∈ edges G O ∪ edges G P → Cross χ f) →
        (∀ q ∈ P.filter (TwoBlue G O), ∀ e ∈ triangleEdges G W,
          e ∈ edges G O → e ∈ triangleEdges G q → ∃ F, FreePage G O A P q F) →
        Hit G (r χ) W := by
  have block : BlockSelector G O A P := by
    intro S B e hs he hm hd
    exact h.block_rules hs he hm hd
  obtain ⟨r,n,hr,hcost,hshape⟩ := h.group_shapes hg block
  refine ⟨r,n,hr,hcost,?_⟩
  intro χ W hw hd hb hc hf
  exact hshape χ W (h.check_shape hw hd hb hc hf)

#print axioms Optimal.group_rules

end Tuza
