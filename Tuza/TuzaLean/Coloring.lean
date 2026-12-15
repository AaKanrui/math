import TuzaLean.Selection
import TuzaLean.PrivateFaces

/-! # Elementary facts on two-colored triangles and batches of rules -/

noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {T W J q L : Finset V}
    {O A P S : Finset (Finset V)} {g e t f : Sym2 V} {χ : V → Bool}
    {C D : Finset (Sym2 V)} {tau n : ℕ}

namespace Coloring

/-- A binary coloring has no rainbow triangle. -/
theorem same_edge (ht : G.IsNClique 3 T) (χ : V → Bool) :
    ∃ e ∈ triangleEdges G T, ¬ Cross χ e := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  rw [edges_of_three ha hb hc]
  simp only [exists_mem_insert,mem_singleton,exists_eq_left,cross_pair,not_not]
  cases χ a <;> cases χ b <;> cases χ c <;> decide

/-- Reorient the two protected edges at their common endpoint. -/
theorem two_labels (ht : G.IsNClique 3 T) (hg : g ∈ triangleEdges G T)
    (he : e ∈ triangleEdges G T) (hne : g ≠ e) :
    ∃ a x y, a ≠ x ∧ a ≠ y ∧ x ≠ y ∧ g = s(a,x) ∧ e = s(a,y) := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  rw [edges_of_three ha hb hc] at hg he
  simp only [mem_insert,mem_singleton] at hg he
  rcases hg with rfl|rfl|rfl <;> rcases he with rfl|rfl|rfl
  · exact (hne rfl).elim
  · exact ⟨a,b,c,ha.ne,hb.ne,hc.ne,rfl,rfl⟩
  · exact ⟨b,a,c,ha.ne.symm,hc.ne,hb.ne,Sym2.eq_swap,rfl⟩
  · exact ⟨a,c,b,hb.ne,ha.ne,hc.ne.symm,rfl,rfl⟩
  · exact (hne rfl).elim
  · exact ⟨c,a,b,hb.ne.symm,hc.ne.symm,ha.ne,Sym2.eq_swap,Sym2.eq_swap⟩
  · exact ⟨b,c,a,hc.ne,ha.ne.symm,hb.ne.symm,rfl,Sym2.eq_swap⟩
  · exact ⟨c,b,a,hc.ne.symm,hb.ne.symm,ha.ne.symm,Sym2.eq_swap,Sym2.eq_swap⟩
  · exact (hne rfl).elim

/-- Shorthand for a hit by the selected edge set. -/
def Hit (G : SimpleGraph V) (C : Finset (Sym2 V)) (W : Finset V) : Prop :=
  ∃ d ∈ C, d ∈ triangleEdges G W

theorem Hit.mono (h : Hit G C W) (hd : C ⊆ D) : Hit G D W := by
  obtain ⟨d,hd',hw⟩ := h
  exact ⟨d,hd hd',hw⟩

theorem Hit.left (h : Hit G C W) : Hit G (C ∪ D) W := h.mono subset_union_left
theorem Hit.right (h : Hit G C W) : Hit G (D ∪ C) W := h.mono subset_union_right

variable [Fintype V]

theorem batch {ι : Type*} (B : Finset ι) (n : ℕ)
    (need : ι → (V → Bool) → Finset V → Prop)
    (h : ∀ i ∈ B, ∃ r, Rate G r n ∧ ∀ χ W, need i χ W → Hit G (r χ) W) :
    ∃ r, Rate G r (n * B.card) ∧ ∀ i ∈ B, ∀ χ W, need i χ W → Hit G (r χ) W := by
  choose! u hu hv using h
  refine ⟨_,Rate.biUnion_const hu,?_⟩
  intro i hi χ W hw
  exact (hv i hi χ W hw).mono fun e he => mem_biUnion.mpr ⟨i,hi,he⟩

end Coloring

end Tuza
