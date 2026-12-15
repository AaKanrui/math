import TuzaLean.ChargedPrivate
import TuzaLean.LinkStats

/-! Disjoint exclusions among the links in Addendum E. -/
noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}

theorem private_subset (h : Optimal G O A P) :
    privateLinks G O A (A ∪ P) ⊆ links G O A P \ charged G O A P := by
  refine subset_sdiff.mpr ⟨?_,(charged_not_private h).symm⟩
  rw [privateLinks_eq h]
  exact filter_subset _ _

theorem v_le_x (h : Optimal G O A P) :
    FaceStats.v G O A P ≤ x G O A P := card_le_card (private_subset h)

theorem remaining_exact (h : Optimal G O A P) :
    ((links G O A P \ charged G O A P) \ privateLinks G O A (A ∪ P)).card +
      FaceStats.v G O A P = x G O A P :=
  card_sdiff_add_card_eq_card (private_subset h)

#print axioms v_le_x
#print axioms remaining_exact

end Tuza.Boundary
