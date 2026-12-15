import TuzaLean.FreePages
import TuzaLean.FaceState

/-! The exact residual margin provided by the grouped page cover. -/

noncomputable section
namespace Tuza.FaceStats
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {gs : List (Sym2 V × Finset (Finset V))} {tau : ℕ}

def r (G : SimpleGraph V) (O A P : Finset (Finset V))
    (gs : List (Sym2 V × Finset (Finset V))) (tau : ℕ) :=
  3 * (A.card + P.card) + (repeatedSources G O A P).card + gs.length -
    (tau + (P.filter (TwoBlue G O)).card)

theorem r_exact (h : Optimal G O A P) (ht : CoverNumber G tau)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    r G O A P gs tau + (tau + (P.filter (TwoBlue G O)).card) =
      3 * (A.card + P.card) + (repeatedSources G O A P).card + gs.length := by
  obtain ⟨C,hc,he⟩ := h.residual_cover_grouped hg
  exact Nat.sub_add_cancel ((Nat.add_le_add_right (ht.2 C hc) _).trans he)

#print axioms r_exact
end Tuza.FaceStats
