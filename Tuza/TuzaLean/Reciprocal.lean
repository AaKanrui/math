import TuzaLean.PageCandidate

/-!
# Choosing the reciprocal patches

A symmetric loop-free relation of degree at most one is a matching.
Orient each edge by a fixed order and pay for its smaller endpoint.
The larger endpoints injectively pay for the second gate.
-/

noncomputable section
namespace Tuza
open Finset
open scoped Classical

private theorem orient_reciprocal {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (r : ι → ι → Prop)
    (hs : ∀ i ∈ S, ∀ j ∈ S, r i j → r j i)
    (hn : ∀ i ∈ S, ¬ r i i)
    (hu : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, r i j → r i k → j = k) :
    ∃ L ⊆ S, 2 * L.card ≤ S.card ∧ ∀ i ∈ S, ∀ j ∈ S, r i j → i ∈ L ∨ j ∈ L := by
  let L := S.filter fun i => ∃ j ∈ S, r i j ∧ i < j
  have hL : L ⊆ S := filter_subset _ _
  have hex (i : ↥L) : ∃ j ∈ S \ L, r i.val j := by
    obtain ⟨hi,j,hj,hij,hlt⟩ := mem_filter.mp i.property
    refine ⟨j,mem_sdiff.mpr ⟨hj,?_⟩,hij⟩
    intro hjL
    obtain ⟨_,k,hk,hjk,hjk'⟩ := mem_filter.mp hjL
    have he := hu j hj i.val hi k hk (hs _ hi _ hj hij) hjk
    exact (not_lt_of_ge hlt.le) (he.symm ▸ hjk')
  choose f hf hr using hex
  let F : ↥L → ↥(S \ L) := fun i => ⟨f i,hf i⟩
  have hi : Function.Injective F := by
    intro i j h
    have h₁ := hL i.property
    have h₂ := hL j.property
    have h₃ := (mem_sdiff.mp (hf i)).1
    have he : f i = f j := congrArg Subtype.val h
    exact Subtype.ext (hu _ h₃ i.val h₁ j.val h₂
      (hs _ h₁ _ h₃ (hr i)) (hs _ h₂ _ h₃ (he.symm ▸ hr j)))
  refine ⟨L,hL,?_,?_⟩
  · have hh := card_le_card_of_injective hi
    have := card_sdiff_add_card_eq_card hL
    omega
  intro i hi j hj hij
  have hne : i ≠ j := by rintro rfl; exact hn _ hi hij
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact Or.inl (mem_filter.mpr ⟨hi,j,hj,hij,hlt⟩)
  exact Or.inr (mem_filter.mpr ⟨hj,i,hi,hs _ hi _ hj hij,hlt⟩)

theorem reciprocal_reps {ι : Type*} [DecidableEq ι] (H B : Finset ι) (r : ι → ι → Prop)
    (hb : B ⊆ H)
    (hs : ∀ i ∈ H \ B, ∀ j ∈ H \ B, r i j → r j i)
    (hn : ∀ i ∈ H \ B, ¬ r i i)
    (hu : ∀ i ∈ H \ B, ∀ j ∈ H \ B, ∀ k ∈ H \ B, r i j → r i k → j = k) :
    ∃ L ⊆ H \ B, B.card + 2 * L.card ≤ H.card ∧
      ∀ i ∈ H \ B, ∀ j ∈ H \ B, r i j → i ∈ L ∨ j ∈ L := by
  let S := H \ B
  have hs' : S.card + B.card = H.card := card_sdiff_add_card_eq_card hb
  letI : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨L,hL,hc,he⟩ := orient_reciprocal S r hs hn hu
  exact ⟨L,hL,by omega,he⟩

theorem Optimal.patch_reciprocal {V : Type*} {G : SimpleGraph V}
    {O A P S H B : Finset (Finset V)} {J : Finset (Sym2 V)}
    (h : Optimal G O A P)
    (hS : S ⊆ P.filter (TwoBlue G O)) (hH : H ⊆ P.filter (TwoBlue G O))
    (hSH : Disjoint S H) {b j : ℕ}
    (hinge_count : J.card + b ≤ S.card + j)
    (hB : B ⊆ H)
    (hhit : ∀ T ∈ B, ∃ e ∈ bluePart G O T, e ∈ pageCandidateCore G O A P S H J)
    (r : Finset V → Finset V → Prop)
    (hs : ∀ i ∈ H \ B, ∀ j ∈ H \ B, r i j → r j i)
    (hn : ∀ i ∈ H \ B, ¬ r i i)
    (hu : ∀ i ∈ H \ B, ∀ j ∈ H \ B, ∀ k ∈ H \ B, r i j → r i k → j = k) :
    ∃ L ⊆ H \ B,
      (pageCandidate G O A P S H J B L).card + S.card + H.card + b ≤
        3 * (A.card + P.card) + j ∧
      ∀ i ∈ H \ B, ∀ j ∈ H \ B, r i j → i ∈ L ∨ j ∈ L := by
  obtain ⟨L,hL,hc,he⟩ := reciprocal_reps H B r hB hs hn hu
  exact ⟨L,hL,h.pageCandidate_budget hS hH hSH hinge_count hB (hL.trans sdiff_subset) hc hhit,he⟩

#print axioms reciprocal_reps
#print axioms Optimal.patch_reciprocal

end Tuza
