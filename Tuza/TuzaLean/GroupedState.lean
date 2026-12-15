import TuzaLean.SingleMarks
import TuzaLean.ResidualStats
import TuzaLean.LinkStats

/-!
# From the graph estimates to a charged certificate

All counts below are fixed by the selected packing and an arbitrary
greedy grouping. The two coloring bounds differ only in the cost of
set-aside triangles: two per charged link or four per charged position.
The same grouping must be used for both bounds.
-/

noncomputable section
namespace Tuza.FaceStats
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {gs : List (Sym2 V × Finset (Finset V))} {tau : ℕ}

def d (G : SimpleGraph V) (O A P : Finset (Finset V))
    (gs : List (Sym2 V × Finset (Finset V))) (tau : ℕ) :=
  3 * (A.card + P.card) + (privateHinges G O A P gs).card -
    (tau + (singles G O A P gs).card + (repeatedSources G O A P).card +
      (privateSingles G O A P gs).card)

theorem d_exact (hd :
    tau + (singles G O A P gs).card + (repeatedSources G O A P).card +
      (privateSingles G O A P gs).card ≤
    3 * (A.card + P.card) + (privateHinges G O A P gs).card) :
    d G O A P gs tau + (tau + (singles G O A P gs).card + (repeatedSources G O A P).card +
      (privateSingles G O A P gs).card) =
    3 * (A.card + P.card) + (privateHinges G O A P gs).card :=
  Nat.sub_add_cancel hd

/-- Arithmetic for the two choices of boundary charge. -/
private theorem combine {k a m p j y h l b tau D eta r d x u alpha z n : ℕ}
    (he : eta + (a + m) = k)
    (hd : d + (tau + l + h + b) = 3 * (a + m) + j)
    (hr : r + (tau + p) = 3 * (a + m) + h + y)
    (hD : D + (tau + 2 * a + p + j) = 4 * k + 6 * eta)
    (ha : alpha + (tau + a + u) = 3 * k)
    (hx : x + z = u) (hn : n ≤ r)
    (hc : 12 * tau + 4 * a + 8 * h + 9 * y ≤
      4 * (3 * k + 3 * a + p) + 8 * p + 12 * k + 2 * z + l + b + 2 * j)
    (hs : 12 * tau + 4 * a + 8 * h + 9 * y ≤
      4 * (3 * k + 3 * a + p) + 8 * p + 12 * k + 4 * n + l + b + 2 * j) :
    27 * tau + 12 * eta + 9 * r + d + 3 * D + 2 * alpha + 2 * x ≤ 72 * k ∧
    27 * tau + 12 * eta + 5 * r + d + 3 * D + 2 * alpha + 2 * u ≤ 72 * k := by
  omega

/-- Algebraic assembly for a concrete greedy grouping. -/
theorem estimates_of_grouped_bounds
    (h : Optimal G O A P) (ht : CoverNumber G tau)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (hreg : tau + A.card + u G O A P ≤ 3 * O.card ∧
      tau + A.card + u G O A P + t G O P ≤ 3 * O.card + sigma G O A P)
    (hres : (Boundary.sites G O A P).card ≤ r G O A P gs tau ∧
      cp G O A P + v G O A P + t G O P ≤
        Boundary.x G O A P + 2 * alpha G O A P tau + r G O A P gs tau + sigma G O A P)
    (hd : tau + (singles G O A P gs).card + (repeatedSources G O A P).card +
      (privateSingles G O A P gs).card ≤
      3 * (A.card + P.card) + (privateHinges G O A P gs).card)
    (hc : ∀ w : ℕ, w = 2 * (Boundary.charged G O A P).card ∨
      w = 4 * (Boundary.sites G O A P).card →
      12 * tau + 4 * A.card + 8 * (repeatedSources G O A P).card + 9 * gs.length ≤
      4 * (3 * O.card + 3 * A.card + (P.filter (TwoBlue G O)).card) +
      8 * (P.filter (TwoBlue G O)).card + 12 * O.card + w + (singles G O A P gs).card +
      (privateSingles G O A P gs).card + 2 * (privateHinges G O A P gs).card) :
    Estimates G O A P tau (privateHinges G O A P gs).card (Boundary.x G O A P)
      (r G O A P gs tau) (d G O A P gs tau) := by
  have hh := combine (Nat.sub_add_cancel h.parameters.2) (d_exact hd) (r_exact h ht hg)
    (grouped_gap h ht hg).exact_sum (alpha_exact hreg.1) (Boundary.x_add_charged h)
    hres.1 (hc _ (.inl rfl)) (hc _ (.inr rfl))
  exact ⟨hreg.1,hreg.2,hres.2,hh.1,hh.2⟩

#print axioms estimates_of_grouped_bounds

end Tuza.FaceStats
