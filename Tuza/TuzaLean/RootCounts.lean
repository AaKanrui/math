import TuzaLean.Grouping
import TuzaLean.MarkedHinges

/-!
# Counting the occupied blue edges in both packings

Retaining the roots with three occupied edges gives exactly the extra
subtraction in the marked-cover slack.
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V ι : Type*} {G : SimpleGraph V} {T : Finset V}
  {O A P K : Finset (Finset V)} {k tau : ℕ}

def ThreeBlue (G : SimpleGraph V) (O : Finset (Finset V)) (T : Finset V) : Prop :=
  (triangleEdges G T ∩ edges G O).card = 3

theorem Packing.edgeIntersectionCard (h : Packing G O) (B : Finset (Sym2 V)) :
    (edges G O ∩ B).card = ∑ T ∈ O, (triangleEdges G T ∩ B).card := by
  rw [edges,Finset.biUnion_inter,Finset.card_biUnion]
  intro T ht U hu hn
  exact Finset.disjoint_left.mpr fun _ he hf =>
    Finset.disjoint_left.mp (h.edges_disjoint ht hu hn)
      (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1

theorem Packing.root_account (h : Packing G O)
    (hh : ∀ T ∈ O, ¬ Disjoint (triangleEdges G T) (edges G K)) :
    (edges G O ∩ edges G K).card + (O.filter (OneBlue G K)).card =
      2 * O.card + (O.filter (ThreeBlue G K)).card := by
  have sum : ∑ T ∈ O, ((triangleEdges G T ∩ edges G K).card +
      (if OneBlue G K T then 1 else 0)) =
      ∑ T ∈ O, (2 + (if ThreeBlue G K T then 1 else 0) : ℕ) := by
    apply Finset.sum_congr rfl
    intro T ht
    obtain ⟨e,he,hf⟩ := Finset.not_disjoint_iff.mp (hh _ ht)
    have hl : 0 < (triangleEdges G T ∩ edges G K).card :=
      Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨he,hf⟩⟩
    have hr := (Finset.card_le_card (Finset.inter_subset_left
      (s₁ := triangleEdges G T) (s₂ := edges G K))).trans (triangleEdges_card_le_three (h.1 _ ht))
    unfold OneBlue ThreeBlue
    split <;> split <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← h.edgeIntersectionCard,
    ← Finset.sum_filter, ← Finset.sum_filter] at sum
  simpa [Nat.mul_comm] using sum

theorem Packing.one_account (h : Packing G A)
    (ha : ∀ T ∈ A, OneBlue G O T) : (edges G A ∩ edges G O).card = A.card := by
  rw [h.edgeIntersectionCard]
  exact (Finset.sum_congr rfl (fun T ht => show
    (triangleEdges G T ∩ edges G O).card = 1 from ha _ ht)).trans (by simp)

theorem Packing.source_account (h : Packing G P)
    (hp : ∀ T ∈ P, TwoBlue G O T ∨ ThreeBlue G O T) :
    (edges G P ∩ edges G O).card + (P.filter (TwoBlue G O)).card = 3 * P.card := by
  have sum : ∑ T ∈ P, ((triangleEdges G T ∩ edges G O).card +
      (if TwoBlue G O T then 1 else 0)) = ∑ _T ∈ P, (3 : ℕ) := by
    apply Finset.sum_congr rfl
    intro T ht
    have he := hp T ht
    unfold TwoBlue ThreeBlue at he
    unfold TwoBlue
    split <;> omega
  rw [Finset.sum_add_distrib, ← h.edgeIntersectionCard, ← Finset.sum_filter] at sum
  simpa [Nat.mul_comm] using sum

/-- In subtraction-free form: c₁ = 2a + p − k + 3η + c₃. -/
theorem Outer.occupied_identity (h : Outer G O A)
    (hP : Packing G P) (hd : Disjoint (edges G A) (edges G P))
    (hp : ∀ T ∈ P, TwoBlue G O T ∨ ThreeBlue G O T)
    (hh : ∀ T ∈ O, ¬ Disjoint (triangleEdges G T) (edges G (A ∪ P))) :
    2 * O.card + (O.filter (ThreeBlue G (A ∪ P))).card + 2 * A.card +
      (P.filter (TwoBlue G O)).card =
      3 * (A ∪ P).card + (O.filter (OneBlue G (A ∪ P))).card := by
  have hroot := h.roots.root_account hh
  have hs := hP.source_account hp
  have ha := h.pages.one_account h.blue
  have hx : Disjoint (edges G A ∩ edges G O) (edges G P ∩ edges G O) :=
    Finset.disjoint_left.mpr fun _ he hf =>
      Finset.disjoint_left.mp hd (Finset.mem_inter.mp he).1 (Finset.mem_inter.mp hf).1
  rw [edges_union,Finset.inter_comm,Finset.union_inter_distrib_right,
    Finset.card_union_of_disjoint hx] at hroot
  rw [Finset.card_union_of_disjoint (h.pages.disjoint_of_edges hd)]
  omega

/-- Extra c₃ term retained in the marked bound, yielding w ≥ 0. -/
theorem Outer.marked_slack {F : ι → Marked.Mark V} {I : Finset ι}
    (h : Outer G O A) (hk : PackingNumber G O.card) (ht : CoverNumber G tau)
    (hP : Packing G P) (hd : Disjoint (edges G A) (edges G P))
    (hp : ∀ T ∈ P, TwoBlue G O T ∨ ThreeBlue G O T)
    (hh : ∀ T ∈ O, ¬ Disjoint (triangleEdges G T) (edges G (A ∪ P)))
    (hv : ∀ i ∈ I, Marked.Private G O (A ∪ P) (F i))
    (ho : Set.InjOn (fun i => (F i).owner) I)
    (hs : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (F i).sides (F j).sides) :
    tau + 2 * A.card + (P.filter (TwoBlue G O)).card +
      (I.image (fun i => (F i).hinge)).card + (O.filter (ThreeBlue G (A ∪ P))).card ≤
      4 * O.card + 6 * (O.card - (A ∪ P).card) := by
  have hK := h.pages.union hP hd
  have hm := Marked.hinge_bound hk ht h.roots hK hv ho hs
  have hi := h.occupied_identity hP hd hp hh
  have he := h.max _ hK
  omega

#print axioms Tuza.Outer.occupied_identity
#print axioms Tuza.Outer.marked_slack
end Tuza
