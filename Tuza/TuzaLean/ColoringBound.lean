import TuzaLean.InitialRules
import TuzaLean.GroupRules

/-! # Two-coloring bound with either boundary charge schedule -/

noncomputable section
namespace Tuza
open FaceStats
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {gs : List (Sym2 V × Finset (Finset V))} {tau : ℕ}

/-- Each boundary schedule yields a coloring estimate.  Group size and
the number of repeated sources enter with negative coefficients. -/
theorem coloring_bound (h : Optimal G O A P) (ht : CoverNumber G tau)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (w : ℕ) (hw : w = 2 * (Boundary.charged G O A P).card ∨
      w = 4 * (Boundary.sites G O A P).card) :
    12 * tau + 4 * A.card + 8 * (repeatedSources G O A P).card + 9 * gs.length ≤
      4 * (3 * O.card + 3 * A.card + (P.filter (TwoBlue G O)).card) +
      8 * (P.filter (TwoBlue G O)).card + 12 * O.card + w + (singles G O A P gs).card +
      (privateSingles G O A P gs).card + 2 * (privateHinges G O A P gs).card := by
  obtain ⟨r,n,hr,hc,hcover⟩ := h.group_rules hg
  have hh := Coloring.combine h ht hw hr hcover
  omega

#print axioms coloring_bound

end Tuza
