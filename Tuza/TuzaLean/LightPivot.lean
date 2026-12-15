import TuzaLean.BoundaryCost

/-!
# Closing the component at a free page

B is obtained by replacing the unpaired component U by all internal
sources except the link, together with the boundary triangle. The test
packing consists of the original pages, external sources X and U.
The free page first has to meet U. Then it can replace the root R to
produce the final maximum packing, with no other member of P touching R.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P B X U : Finset (Finset V)} {R F Y : Finset V}

theorem zero_disjoint (h : cost G X U = 0) : Disjoint (edges G X) (edges G U) :=
  disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h)

theorem cost_mono_right (hs : X ⊆ U) : cost G B X ≤ cost G B U := by
  rw [cost_symm G B X,cost_symm G B U]
  exact cost_mono hs

theorem meet_cost (hm : Meet G R F) : 1 ≤ cost G {R} {F} :=
  cost_positive (by rw [edges_singleton,edges_singleton]; exact hm)

structure Pivot (G : SimpleGraph V) (O A P B X U : Finset (Finset V)) (R F : Finset V) : Prop where
  roots : Packing G B
  root_size : B.card = O.card
  test : Packing G (A ∪ X ∪ U)
  test_size : (A ∪ X ∪ U).card = A.card + (P.filter (TwoBlue G O)).card
  test_cost : cost G (A ∪ X ∪ U) B ≤ A.card + 2 * (P.filter (TwoBlue G O)).card
  page_cost : cost G A B ≤ A.card + 1
  root : R ∈ B
  spine : 1 ≤ cost G {R} A
  page : G.IsNClique 3 F
  avoid : Disjoint (edges G (A ∪ X)) (triangleEdges G F)
  meet : Meet G R F
  budget : cost G B {F} + cost G U {F} ≤ 2

namespace Pivot
variable (r : Pivot G O A P B X U R F)
include r

theorem exit (h : Optimal G O A P) : 1 ≤ cost G U {F} := by
  by_contra! hn
  have hd := zero_disjoint (show cost G U {F} = 0 by omega)
  rw [edges_singleton] at hd
  have hc := r.budget
  exact no_more h r.roots r.root_size r.test r.test_size r.test_cost r.page
    (by rw [edges_union,disjoint_union_left]; exact ⟨r.avoid,hd⟩)
    (by rw [cost_symm]; omega)

theorem replace (h : Optimal G O A P) :
    Packing G (B.erase R ∪ {F}) ∧ (B.erase R ∪ {F}).card = O.card ∧
    cost G A (B.erase R ∪ {F}) ≤ A.card ∧
    cost G (A ∪ X ∪ U) (B.erase R ∪ {F}) ≤ A.card + 2 * (P.filter (TwoBlue G O)).card := by
  have hF := cost_erase (H := {F}) r.roots r.root
  have hR := meet_cost r.meet
  have hU := r.exit h
  have hB := r.budget
  have hd := zero_disjoint (show cost G (B.erase R) {F} = 0 by omega)
  have hp := r.roots.of_subset (erase_subset R _)
  have hf : cost G (A ∪ X) {F} = 0 := cost_disjoint (by rw [edges_singleton]; exact r.avoid)
  have ha : cost G A {F} ≤ cost G (A ∪ X) {F} := cost_mono subset_union_left
  refine ⟨hp.union (Packing.single r.page) hd,?_,?_,?_⟩
  · rw [card_union_of_disjoint (hp.disjoint_of_edges hd),card_singleton,
      card_erase_add_one r.root,r.root_size]
  · have h₁ := cost_erase (H := A) r.roots r.root
    have h₂ := cost_union G (B.erase R) {F} A
    rw [cost_symm G {F} A] at h₂
    have h₃ := r.page_cost
    rw [cost_symm G A B] at h₃
    have h₄ := r.spine
    rw [cost_symm]
    omega
  have h₁ := cost_erase (H := A ∪ X ∪ U) r.roots r.root
  have h₂ := cost_union G (B.erase R) {F} (A ∪ X ∪ U)
  have h₃ := r.test_cost
  rw [cost_symm G (A ∪ X ∪ U) B] at h₃
  have h₄ := r.spine.trans (cost_mono_right
    (show A ⊆ A ∪ X ∪ U from subset_union_left.trans subset_union_left))
  have h₅ := cost_union G (A ∪ X) U {F}
  rw [cost_symm G {F} (A ∪ X ∪ U)] at h₂
  rw [cost_symm]
  omega

/-- Any extra occupied triangle at the page's root would supply an
extra source. Two lost edges are ruled out by testing A ∪ {Y}. -/
theorem excludes (h : Optimal G O A P)
    (hy : G.IsNClique 3 Y) (hm : Meet G R Y)
    (hdy : Disjoint (edges G (A ∪ X)) (triangleEdges G Y))
    (hfy : Disjoint (triangleEdges G F) (triangleEdges G Y))
    (hby : cost G B {Y} + cost G U {Y} ≤ 3) : False := by
  obtain ⟨hp,hk,ha,ht⟩ := r.replace h
  have h₁ := cost_erase (H := {Y}) r.roots r.root
  have h₂ := cost_union G (B.erase R) {F} {Y}
  have h₃ := meet_cost hm
  have h₄ : cost G {F} {Y} = 0 := cost_disjoint (by rw [edges_singleton,edges_singleton]; exact hfy)
  have h₅ : Disjoint (edges G A) (triangleEdges G Y) := hdy.mono_left (edges_mono subset_union_left)
  have h₆ := h.outer.pages.union (Packing.single hy) (by simpa using h₅)
  have h₇ := (cost_test h hp hk h₆).1
  rw [add_card h.outer.pages h₅] at h₇
  have h₈ := cost_union G A {Y} (B.erase R ∪ {F})
  rw [cost_symm G {Y} (B.erase R ∪ {F})] at h₈
  have hu := zero_disjoint (show cost G U {Y} = 0 by omega)
  rw [edges_singleton] at hu
  exact no_more h hp hk r.test r.test_size ht hy
    (by rw [edges_union,disjoint_union_left]; exact ⟨hdy,hu⟩)
    (by rw [cost_symm]; omega)

end Pivot

#print axioms Pivot.excludes
end Tuza.Boundary
