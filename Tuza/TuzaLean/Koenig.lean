import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum

/-!
# The bipartite matching step

Apply Hall's theorem with extra neighbours and retain only assignments
to real vertices. The three maps below need not distinguish parallel
hyperedges.
-/

noncomputable section
open Finset
open scoped Classical

namespace Tuza.Ryser

variable {E A B C : Type*} [Fintype E] [Fintype A] [Fintype B]

def Cover (a : E → A) (b : E → B) (c : E → C)
    (X : Finset A) (Y : Finset B) (Z : Finset C) : Prop :=
  ∀ t, a t ∈ X ∨ b t ∈ Y ∨ c t ∈ Z

def Pack (a : E → A) (b : E → B) (c : E → C) (M : Finset E) : Prop :=
  Set.InjOn a ↑M ∧ Set.InjOn b ↑M ∧ Set.InjOn c ↑M

def NoCover (a : E → A) (b : E → B) (c : E → C) (L : ℕ) : Prop :=
  ∀ X Y Z, Cover a b c X Y Z → L < X.card + Y.card + Z.card

lemma hall_pad (N : B → Finset C) (L : ℕ)
    (h : ∀ X : Finset B, L < (univ \ X).card + (X.biUnion N).card) :
    ∃ d : ℕ, ∃ f : B → C ⊕ Fin d, Function.Injective f ∧
    (∀ x y, f x = Sum.inl y → y ∈ N x) ∧ L < (univ.image f).toLeft.card := by
  let d := Fintype.card B - L - 1
  let v : B → Finset (C ⊕ Fin d) := fun x => (N x).disjSum univ
  have hB : L < Fintype.card B := by simpa using h ∅
  have hall : ∀ X : Finset B, X.card ≤ (X.biUnion v).card := by
    intro X
    rcases eq_empty_or_nonempty X with rfl|⟨x,hx⟩
    · simp
    have hsub : (X.biUnion N).disjSum (univ : Finset (Fin d)) ⊆ X.biUnion v := by
      intro w hw
      rcases mem_disjSum.mp hw with ⟨y,hy,rfl⟩|⟨i,hi,rfl⟩
      · obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp hy
        exact mem_biUnion.mpr ⟨z,hz,inl_mem_disjSum.mpr hyz⟩
      · exact mem_biUnion.mpr ⟨x,hx,inr_mem_disjSum.mpr hi⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_disjSum,card_univ,Fintype.card_fin]
    have eq := card_sdiff_add_card_eq_card (subset_univ X)
    rw [card_univ] at eq
    have := h X
    unfold d
    omega
  obtain ⟨f,hi,hv⟩ := (all_card_le_biUnion_card_iff_existsInjective' v).mp hall
  refine ⟨d,f,hi,?_,?_⟩
  · intro x y he
    exact inl_mem_disjSum.mp (he ▸ hv x : Sum.inl y ∈ (N x).disjSum (univ : Finset (Fin d)))
  · have eq := card_toLeft_add_card_toRight (u := univ.image f)
    rw [card_image_iff.mpr hi.injOn,card_univ] at eq
    have hb := card_le_univ (univ.image f).toRight
    rw [Fintype.card_fin] at hb
    have hd : d + L + 1 = Fintype.card B := by unfold d; omega
    omega

/-- After keeping the colours S, a large matching on the B,C projections
must exist, or these projections together with the discarded colours
would furnish a small cover. -/
lemma large_matching {a : E → A} {b : E → B} {c : E → C} {L : ℕ}
    (h : NoCover a b c L) (S : Finset A) :
    ∃ M : Finset E, (∀ t ∈ M, a t ∈ S) ∧ Set.InjOn b ↑M ∧ Set.InjOn c ↑M ∧
      L < (univ \ S).card + M.card := by
  by_cases hk : L < (univ \ S).card
  · exact ⟨∅, by simp [hk]⟩
  let N (x : B) := (univ.filter fun t : E => a t ∈ S ∧ b t = x).image c
  have hall : ∀ X : Finset B, L - (univ \ S).card < (univ \ X).card + (X.biUnion N).card := by
    intro X
    have hc : Cover a b c (univ \ S) (univ \ X) (X.biUnion N) := by
      intro t
      by_cases ha : a t ∈ S
      · by_cases hb : b t ∈ X
        · exact Or.inr (Or.inr (mem_biUnion.mpr ⟨b t,hb,mem_image.mpr
            ⟨t,mem_filter.mpr ⟨mem_univ _,ha,rfl⟩,rfl⟩⟩))
        · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_univ _,hb⟩))
      · exact Or.inl (mem_sdiff.mpr ⟨mem_univ _,ha⟩)
    have := h _ _ _ hc
    omega
  obtain ⟨d,f,hf,hv,hl⟩ := hall_pad N _ hall
  let D := (univ.image f).toLeft
  have hw : ∀ y : ↥D, ∃ t : E, a t ∈ S ∧ f (b t) = Sum.inl y.val ∧ c t = y.val := by
    intro y
    obtain ⟨x,_,he⟩ := mem_image.mp (mem_toLeft.mp y.property)
    obtain ⟨t,ht,hty⟩ := mem_image.mp (hv x y.val he)
    obtain ⟨_,hat,hbt⟩ := mem_filter.mp ht
    exact ⟨t,hat,hbt.symm ▸ he,hty⟩
  choose g hg using hw
  have hi : Function.Injective g := by
    intro x y he
    exact Subtype.ext ((hg x).2.2.symm.trans ((congrArg c he).trans (hg y).2.2))
  refine ⟨D.attach.image g, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact (hg x).1
  · intro t ht u hu he
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    exact congrArg g (Subtype.ext (Sum.inl.inj
      ((hg x).2.1.symm.trans ((congrArg f he).trans (hg y).2.1))))
  · intro t ht u hu he
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    obtain ⟨y,_,rfl⟩ := mem_image.mp hu
    exact congrArg g (Subtype.ext ((hg x).2.2.symm.trans (he.trans (hg y).2.2)))
  · rw [card_image_iff.mpr hi.injOn,card_attach]
    change L - (univ \ S).card < D.card at hl
    omega

end Tuza.Ryser

