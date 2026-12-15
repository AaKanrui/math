import TuzaLean.ResidualRepair
import TuzaLean.OppositeSaving

/-!
# Addenda F and G: applying both repairs at the charged sites

The page repair and the tripartite repair start from the same retained
edges. In the latter we also keep the gain for the selected doubles.
-/

noncomputable section
namespace Tuza
open Finset FaceStats Boundary
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {τ : ℕ} {gs : List (Sym2 V × Finset (Finset V))}

/-- The unrelaxed double-contact gain and the full saving for the
charged sites are available in the same estimate. -/
theorem Optimal.residual_strong (h : Optimal G O A P) (ht : CoverNumber G τ)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    (sites G O A P).card ≤ r G O A P gs τ ∧
    cp G O A P + (sites G O A P).card + v G O A P + 2 * (t G O P - sigma G O A P) ≤
      x G O A P + 2 * alpha G O A P τ + r G O A P gs τ := by
  have hn : Cleared G O A P (sites G O A P) := no_opposite h
  have hl := sites_light h
  obtain ⟨B,d⟩ := h.retain_doubles
  have hm := d.repair h ht hg hl hn
  have hd := d.gain
  exact ⟨h.cleared_saving ht hg hl hn,by omega⟩

/-- The two residual inequalities used by the 624/235 certificate. -/
theorem Optimal.residual_bounds (h : Optimal G O A P) (ht : CoverNumber G τ)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    (sites G O A P).card ≤ r G O A P gs τ ∧
    cp G O A P + v G O A P + t G O P ≤
      x G O A P + 2 * alpha G O A P τ + r G O A P gs τ + sigma G O A P := by
  obtain ⟨h₁,h₂⟩ := h.residual_strong ht hg
  exact ⟨h₁,by omega⟩

#print axioms Optimal.residual_strong
#print axioms Optimal.residual_bounds

end Tuza
