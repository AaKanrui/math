import TuzaLean.Rainbow
import TuzaLean.Koenig

/-!
# Aharoni's tripartite case of Ryser's conjecture

For any finite system of triples, a cover of size at most twice the
matching number exists. This proof uses a finite mod-two version of the
colourful simplex argument, with no topological axioms and no external
certificates. Multiple indexed triples with the same coordinates are allowed.
-/

noncomputable section
open Finset
open scoped Classical

namespace Tuza.Ryser

open Rainbow

variable {E A B C : Type*} {a : E → A} {b : E → B} {c : E → C} {d : ℕ}

abbrev Aux (E A : Type*) (d : ℕ) := E ⊕ (A × Fin d)

def label (a : E → A) : Aux E A d → A := Sum.elim a Prod.fst

def compatible (b : E → B) (c : E → C) : Aux E A d → Aux E A d → Prop
  | .inl x, .inl y => x = y ∨ (b x ≠ b y ∧ c x ≠ c y)
  | .inr x, .inr y => x = y ∨ x.2 ≠ y.2
  | _, _ => True

lemma sym_compat (b : E → B) (c : E → C) :
    Symmetric (compatible (A := A) (d := d) b c) := by
  rintro (x|x) (y|y) h
  · exact h.elim (fun e => Or.inl e.symm) (fun h' => Or.inr ⟨h'.1.symm,h'.2.symm⟩)
  · trivial
  · trivial
  · exact h.elim (fun e => Or.inl e.symm) (fun h' => Or.inr h'.symm)

lemma pack_left {S : Finset A} {T : Finset (Aux E A d)}
    (ht : Good (label a) (compatible b c) S T) (hinj : Set.InjOn (label (d := d) a) ↑T) :
    Pack a b c T.toLeft ∧ T.card ≤ T.toLeft.card + d := by
  have hright : Set.InjOn (@Prod.snd A (Fin d)) ↑T.toRight := by
    intro x hx y hy he
    exact (ht.2 _ (mem_toRight.mp hx) _ (mem_toRight.mp hy)).resolve_right (fun h => h he)
  have card := card_le_univ (T.toRight.image Prod.snd)
  rw [card_image_iff.mpr hright,Fintype.card_fin] at card
  refine ⟨⟨?_,?_,?_⟩, ?_⟩
  · intro x hx y hy he
    exact Sum.inl.inj (hinj (mem_toLeft.mp hx) (mem_toLeft.mp hy) he)
  · intro x hx y hy he
    exact (ht.2 _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy)).resolve_right (fun h => h.1 he)
  · intro x hx y hy he
    exact (ht.2 _ (mem_toLeft.mp hx) _ (mem_toLeft.mp hy)).resolve_right (fun h => h.2 he)
  · exact (card_toLeft_add_card_toRight (u := T)).symm.le.trans (Nat.add_le_add_left card _)

/-- Each member of U rules out at most two members of a matching M. -/
lemma escape {M U : Finset E} (hb : Set.InjOn b ↑M) (hc : Set.InjOn c ↑M)
    (h : 2 * U.card < M.card) : ∃ x ∈ M, b x ∉ U.image b ∧ c x ∉ U.image c := by
  let X := M.filter (fun t => b t ∈ U.image b)
  let Y := M.filter (fun t => c t ∈ U.image c)
  have hx : X.card ≤ U.card := by
    refine le_trans (card_le_card_of_injOn (t := U.image b) b
      (fun _ hi => (mem_filter.mp hi).2) (hb.mono ?_)) card_image_le
    exact fun _ hi => (mem_filter.mp hi).1
  have hy : Y.card ≤ U.card := by
    refine le_trans (card_le_card_of_injOn (t := U.image c) c
      (fun _ hi => (mem_filter.mp hi).2) (hc.mono ?_)) card_image_le
    exact fun _ hi => (mem_filter.mp hi).1
  have hu := card_union_le X Y
  obtain ⟨x,hxm,hxv⟩ := exists_mem_not_mem_of_card_lt_card
    (show (X ∪ Y).card < M.card by omega)
  exact ⟨x,hxm,fun hh => hxv (mem_union_left _ (mem_filter.mpr ⟨hxm,hh⟩)),
    fun hh => hxv (mem_union_right _ (mem_filter.mpr ⟨hxm,hh⟩))⟩


variable [Fintype E] [Fintype A] [Fintype B]

lemma atlas_no_cover {n : ℕ} (h : NoCover a b c (2*n))
    {S : Finset A} (hs : S.Nonempty) (hd : d + n + 1 = Fintype.card A) :
    ∃ M : Finset (Aux E A d), Atlas (label a) (compatible b c) S M := by
  obtain ⟨x,hx⟩ := hs
  obtain ⟨M,ha,hb,hc,hm⟩ := large_matching h S
  let D := (univ : Finset (Fin d)).image (Prod.mk x)
  have eqD : ∀ y : A × Fin d, y ∈ D ↔ y.1 = x := by
    rintro ⟨y,i⟩
    simp [D,eq_comm]
  refine ⟨M.disjSum D, ⟨?_,?_⟩, ?_⟩
  · rintro (y|y) hy
    · exact ha _ (inl_mem_disjSum.mp hy)
    · change y.1 ∈ S
      rw [(eqD _).mp (inr_mem_disjSum.mp hy)]
      exact hx
  · rintro (u|u) hu (v|v) hv
    · have hu' := inl_mem_disjSum.mp hu
      have hv' := inl_mem_disjSum.mp hv
      by_cases he : u = v
      · exact Or.inl he
      · exact Or.inr ⟨fun heq => he (hb hu' hv' heq),fun heq => he (hc hu' hv' heq)⟩
    · trivial
    · trivial
    · have hu' := (eqD _).mp (inr_mem_disjSum.mp hu)
      have hv' := (eqD _).mp (inr_mem_disjSum.mp hv)
      by_cases he : u.2 = v.2
      · exact Or.inl (Prod.ext (hu'.trans hv'.symm) he)
      · exact Or.inr he
  intro T _ ht
  by_cases hh : ∃ i : Fin d, i ∉ T.toRight.image Prod.snd
  · obtain ⟨i,hi⟩ := hh
    refine ⟨Sum.inr (x,i),inr_mem_disjSum.mpr ((eqD _).mpr rfl),?_⟩
    rintro (y|y) hy
    · trivial
    · exact Or.inr (fun he => hi (mem_image.mpr ⟨y,mem_toRight.mpr hy,he.symm⟩))
  have hlarge : d ≤ T.toRight.card := by
    have hsub : (univ : Finset (Fin d)) ⊆ T.toRight.image Prod.snd := by
      intro i _
      exact by_contra fun hn => hh ⟨i,hn⟩
    have hl := card_le_card hsub
    rw [card_univ, Fintype.card_fin] at hl
    exact hl.trans card_image_le
  have eq := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at eq
  have ht' := card_toLeft_add_card_toRight (u := T)
  obtain ⟨t,hmt,hbt,hct⟩ := escape (U := T.toLeft) hb hc (by omega)
  refine ⟨Sum.inl t,inl_mem_disjSum.mpr hmt,?_⟩
  rintro (y|y) hy
  · have hyl := mem_toLeft.mpr hy
    exact Or.inr ⟨fun he => hbt (mem_image.mpr ⟨y,hyl,he.symm⟩),
      fun he => hct (mem_image.mpr ⟨y,hyl,he.symm⟩)⟩
  · trivial

/-- Aharoni's theorem, formulated with a bound on all packings so that
applications need not construct or choose a maximum packing. -/
theorem tripartite {n : ℕ} (bound : ∀ M : Finset E, Pack a b c M → M.card ≤ n) :
    ∃ X Y Z, Cover a b c X Y Z ∧ X.card + Y.card + Z.card ≤ 2*n := by
  by_contra! hn
  have h : NoCover a b c (2*n) := hn
  have hnA : 2*n < Fintype.card A := by
    simpa using h univ ∅ ∅ (fun _ => Or.inl (mem_univ _))
  let d := Fintype.card A - n - 1
  have hd : d + n + 1 = Fintype.card A := by unfold d; omega
  obtain ⟨T,hg,hi,hcard⟩ := colourful (f := label (d := d) a) (S := univ)
    (sym_compat b c) (fun _ _ hs => atlas_no_cover h hs hd)
  obtain ⟨hp,ht⟩ := pack_left hg hi
  have := bound _ hp
  rw [card_univ] at hcard
  omega

end Tuza.Ryser

