import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.Hall.Finite

/-!
# A mod-two chain argument for a colourful independent set

Finite subsets are simplices, including the empty simplex. We grade by
cardinality (one more than dimension). A cycle can be filled if there is
a compatible set of possible cone points and each face of the relevant
size admits at least one of these points. This version needs no topological
connectivity machinery.
-/

noncomputable section
open Finset
open scoped Classical

namespace Tuza.Rainbow

variable {V W ι : Type*}
abbrev Chain (V : Type*) := Finset V →₀ ZMod 2
def atom (s : Finset V) : Chain V := Finsupp.single s 1

lemma twice (a : Chain V) : a + a = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  simpa only [add_smul, one_smul, zero_smul] using congrArg (fun r : ZMod 2 => r • a) h

/-- Every simplex that occurs with nonzero coefficient satisfies P. -/
def On (P : Finset V → Prop) (z : Chain V) : Prop :=
  ∀ T ∈ z.support, P T

lemma On.mono {P Q : Finset V → Prop} {z : Chain V} (h : On P z)
    (hm : ∀ T, P T → Q T) : On Q z := fun T ht => hm T (h T ht)

lemma On.atom {P : Finset V → Prop} {s : Finset V} (hs : P s) : On P (atom s) := by
  intro T ht
  simp [Tuza.Rainbow.atom,Finsupp.single_apply] at ht
  subst T
  exact hs

lemma On.zero {P : Finset V → Prop} : On P 0 := by simp [On]

lemma On.add {P : Finset V → Prop} {a b : Chain V}
    (ha : On P a) (hb : On P b) : On P (a + b) := by
  intro T ht
  exact (mem_union.mp (Finsupp.support_add ht)).elim (ha T) (hb T)

lemma On.sum {P : Finset V → Prop} {s : Finset ι} {f : ι → Chain V}
    (h : ∀ i ∈ s, On P (f i)) : On P (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (On.zero (P := P))
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact On.add (h a (mem_insert_self _ _)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma On.smul {P : Finset V → Prop} {z : Chain V} (r : ZMod 2)
    (h : On P z) : On P (r • z) := fun T ht => h T (Finsupp.support_smul ht)

def extend (f : Finset V → Chain W) : Chain V →ₗ[ZMod 2] Chain W :=
  Finsupp.linearCombination (ZMod 2) f

@[simp] lemma extend_atom (f : Finset V → Chain W) (s : Finset V) :
    extend f (atom s) = f s := by
  simp [extend, atom, Finsupp.linearCombination_single]

lemma On.extend {P : Finset V → Prop} {Q : Finset W → Prop}
    {z : Chain V} {f : Finset V → Chain W} (h : On P z)
    (hf : ∀ T, P T → On Q (f T)) : On Q (extend f z) := by
  rw [Tuza.Rainbow.extend, Finsupp.linearCombination_apply, Finsupp.sum]
  exact On.sum fun i hi => On.smul _ (hf i (h i hi))

lemma decompose (z : Chain V) : (∑ s ∈ z.support, z s • atom s) = z := by
  simpa [atom, ← Finsupp.single_smul, Finsupp.sum] using Finsupp.sum_single z

lemma double_erase (s : Finset V) (f : Finset V → Chain W) :
    ∑ x ∈ s, ∑ y ∈ s.erase x, f ((s.erase x).erase y) = 0 := by
  rw [sum_sigma' (σ := fun _ => V)]
  apply sum_involution (fun a _ => ⟨a.2, a.1⟩)
  · rintro ⟨x,y⟩ _
    have he : (s.erase x).erase y = (s.erase y).erase x := by
      ext z
      simp only [mem_erase, and_left_comm]
    change f ((s.erase x).erase y) + f ((s.erase y).erase x) = 0
    rw [he, twice]
  · rintro ⟨x,y⟩ h _
    obtain ⟨_, hne, _⟩ := (show x ∈ s ∧ y ≠ x ∧ y ∈ s by
      simpa only [mem_sigma, mem_erase] using h)
    exact fun e => hne (congrArg Sigma.fst e)
  · intro a _
    rfl
  · rintro ⟨x,y⟩ h
    simp only [mem_sigma, mem_erase] at h ⊢
    exact ⟨h.2.2, h.2.1.symm, h.1⟩

def bd : Chain V →ₗ[ZMod 2] Chain V :=
  extend fun s => ∑ x ∈ s, atom (s.erase x)

@[simp] lemma bd_atom (s : Finset V) :
    bd (atom s) = ∑ x ∈ s, atom (s.erase x) := extend_atom _ _

def cone (x : V) : Chain V →ₗ[ZMod 2] Chain V :=
  extend fun s => if x ∈ s then 0 else atom (insert x s)

@[simp] lemma cone_atom (x : V) (s : Finset V) :
    cone x (atom s) = if x ∈ s then 0 else atom (insert x s) := extend_atom _ _

lemma cone_homotopy_atom (x : V) (s : Finset V) :
    bd (cone x (atom s)) = atom s + cone x (bd (atom s)) := by
  rw [cone_atom, bd_atom, map_sum]
  by_cases hx : x ∈ s
  · rw [if_pos hx, map_zero, sum_eq_single_of_mem x hx]
    · simp only [cone_atom, not_mem_erase, ↓reduceIte, insert_erase hx, twice]
    · intro y hy hyx
      rw [cone_atom, if_pos (mem_erase.mpr ⟨hyx.symm, hx⟩)]
  · rw [if_neg hx, bd_atom, sum_insert hx, erase_insert hx]
    congr 1
    apply sum_congr rfl
    intro y hy
    have hxy : x ≠ y := by rintro rfl; exact hx hy
    rw [cone_atom, if_neg (fun h => hx (erase_subset _ _ h)), erase_insert_of_ne hxy]

lemma cone_homotopy (x : V) (z : Chain V) :
    bd (cone x z) = z + cone x (bd z) := by
  conv_lhs => rw [← decompose z]
  simp only [map_sum, map_smul, cone_homotopy_atom, smul_add, sum_add_distrib]
  rw [decompose z]
  congr 1
  conv_rhs => rw [← decompose z]
  simp only [map_sum, map_smul]


def facets (F : Finset V → Chain W) (s : Finset V) : Chain W :=
  ∑ x ∈ s, F (s.erase x)

/-- Build a map one cardinality at a time; the rule only needs its
values and boundary equations on the facets. -/
lemma build (P : Finset V → Prop)
    (Q : Finset V → Chain W → Chain W → Prop)
    (down : ∀ s, P s → ∀ x ∈ s, P (s.erase x))
    (step : ∀ s, P s → ∀ F : Finset V → Chain W,
      (∀ x ∈ s, Q (s.erase x) (F (s.erase x)) (facets F (s.erase x))) →
      ∃ z, Q s z (facets F s)) (n : ℕ) :
    ∃ F : Finset V → Chain W, ∀ s, P s → s.card < n → Q s (F s) (facets F s) := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ _ h => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih
    have h : ∀ s, ∃ z, P s → s.card < n+1 → Q s z (facets F s) := by
      intro s
      by_cases hs : s.card < n
      · exact ⟨F s, fun hp _ => hF s hp hs⟩
      by_cases hp : P s ∧ s.card < n+1
      · obtain ⟨z,hz⟩ := step s hp.1 F fun x hx => hF _ (down s hp.1 _ hx) (by
          have := card_erase_lt_of_mem hx
          have := hp.2
          omega)
        exact ⟨z, fun _ _ => hz⟩
      · exact ⟨0, fun p h' => (hp ⟨p,h'⟩).elim⟩
    choose G hG using h
    let H := fun s : Finset V => if s.card < n then F s else G s
    refine ⟨H, ?_⟩
    intro s p h'
    have eq : facets H s = facets F s := by
      apply sum_congr rfl
      intro x hx
      have := card_erase_lt_of_mem hx
      exact if_pos (show (s.erase x).card < n by omega)
    rw [eq]
    dsimp [H]
    split
    · exact hF _ p (by assumption)
    · exact hG _ p h'

lemma On.cone {P Q : Finset V → Prop} {z : Chain V} (x : V) (h : On P z)
    (ins : ∀ t, P t → x ∉ t → Q (insert x t)) : On Q (cone x z) := by
  unfold Tuza.Rainbow.cone
  refine On.extend h ?_
  intro t ht
  by_cases hx : x ∈ t
  · simp [hx, On.zero]
  · simpa [hx] using On.atom (ins t ht hx)

/-- Extend a boundary identity from simplices in the support of a chain. -/
lemma extend_identity {P : Finset V → Prop} {z : Chain V}
    (h : On P z) (F : Finset V → Chain V)
    (hF : ∀ t, P t → bd (F t) = atom t + facets F t) :
    bd (extend F z) = z + extend F (bd z) := by
  rw [← decompose z, map_sum, map_sum, map_sum, map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  simp only [map_smul, extend_atom, hF t (h _ ht), smul_add, bd_atom,
    map_sum, facets]

/-- Map each simplex to its set of colours, dropping rank-deficient images. -/
def proj (f : V → W) : Chain V →ₗ[ZMod 2] Chain W :=
  extend fun s => if Set.InjOn f ↑s then atom (s.image f) else 0

@[simp] lemma proj_atom (f : V → W) (s : Finset V) :
    proj f (atom s) = if Set.InjOn f ↑s then atom (s.image f) else 0 := extend_atom _ _

lemma image_erase_injOn {f : V → W} {s : Finset V} {x : V}
    (hf : Set.InjOn f ↑s) (hx : x ∈ s) : (s.erase x).image f = (s.image f).erase (f x) := by
  ext y
  simp only [mem_image, mem_erase]
  constructor
  · rintro ⟨w, ⟨hne,hw⟩,rfl⟩
    exact ⟨fun h => hne (hf hw hx h), w, hw, rfl⟩
  · rintro ⟨hne,w,hw,rfl⟩
    exact ⟨w, ⟨fun h => hne (congrArg f h), hw⟩, rfl⟩

lemma image_erase_dup {f : V → W} {s : Finset V} {x y : V}
    (hy : y ∈ s) (hne : x ≠ y) (he : f x = f y) : (s.erase x).image f = s.image f := by
  apply Subset.antisymm (image_mono f (erase_subset _ _))
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  by_cases h : w = x
  · subst w
    exact mem_image.mpr ⟨y, mem_erase.mpr ⟨hne.symm, hy⟩, he.symm⟩
  exact mem_image.mpr ⟨w, mem_erase.mpr ⟨h,hw⟩, rfl⟩

lemma proj_boundary_atom (f : V → W) (s : Finset V) :
    bd (proj f (atom s)) = proj f (bd (atom s)) := by
  rw [bd_atom, proj_atom, map_sum]
  by_cases hf : Set.InjOn f ↑s
  · rw [if_pos hf, bd_atom, sum_image (fun _ h _ h' he => hf h h' he)]
    apply sum_congr rfl
    intro x hx
    have hi : Set.InjOn f ↑(s.erase x) :=
      hf.mono (fun _ h => erase_subset _ _ h)
    rw [proj_atom, if_pos hi, image_erase_injOn hf hx]
  rw [if_neg hf, map_zero]
  unfold Set.InjOn at hf
  push_neg at hf
  obtain ⟨x,hx,y,hy,he,hne⟩ := hf
  have hy' := mem_erase.mpr ⟨hne.symm, (show y ∈ s from hy)⟩
  rw [← add_sum_erase _ _ (show x ∈ s from hx), ← add_sum_erase _ _ hy']
  have h0 : ∑ z ∈ (s.erase x).erase y, proj f (atom (s.erase z)) = 0 := by
    apply sum_eq_zero
    intro z hz
    obtain ⟨hzy,hz⟩ := mem_erase.mp hz
    obtain ⟨hzx,_⟩ := mem_erase.mp hz
    rw [proj_atom, if_neg]
    intro hh
    exact hne (hh (mem_erase.mpr ⟨hzx.symm,hx⟩) (mem_erase.mpr ⟨hzy.symm,hy⟩) he)
  rw [h0, add_zero, proj_atom, proj_atom]
  simp only [← card_image_iff,
    image_erase_dup hy hne he, image_erase_dup hx hne.symm he.symm,
    card_erase_of_mem hx, card_erase_of_mem hy, twice]

lemma proj_boundary (f : V → W) (z : Chain V) : bd (proj f z) = proj f (bd z) := by
  rw [← decompose z]
  simp only [map_sum, map_smul, proj_boundary_atom]

lemma atom_not_zero (s : Finset V) : atom s ≠ 0 := by
  simp [atom]

lemma bd_atom_facet {x : V} {s : Finset V} (hx : x ∈ s) :
    bd (atom s) (s.erase x) = 1 := by
  rw [bd_atom, Finsupp.finset_sum_apply, sum_eq_single_of_mem x hx]
  · simp [atom]
  · intro y hy hne
    have h : s.erase y ≠ s.erase x := fun h => hne (erase_injOn s hy hx h)
    simp [atom, Finsupp.single_apply, h]

lemma forced_atom {z : Chain V} {s : Finset V} (hs : s.Nonempty)
    (hz : On (fun t => t = s) z) (hb : bd z = bd (atom s)) : z = atom s := by
  have e : z = z s • atom s := by
    ext t
    by_cases ht : s = t
    · subst t
      simp [atom]
    · have hzt : z t = 0 := by
        by_contra hne
        exact ht (hz t (Finsupp.mem_support_iff.mpr hne)).symm
      simp [atom,Finsupp.single_apply,ht,hzt]
  obtain ⟨x,hx⟩ := hs
  have h : z s = 1 := by
    have hm : bd (z s • atom s) (s.erase x) = bd (atom s) (s.erase x) :=
      congrArg (fun w : Chain V => w (s.erase x)) ((congrArg bd e).symm.trans hb)
    simpa [map_smul, Finsupp.smul_apply, bd_atom_facet hx, -bd_atom] using hm
  rw [e,h,one_smul]

lemma proj_singleton {z : Chain V} {s : Finset W} {f : V → W}
    (hz : On (fun t => t.image f ⊆ s ∧ t.card = s.card) z) :
    On (fun t => t = s) (proj f z) := by
  unfold proj
  refine On.extend hz ?_
  intro t ht
  split
  · apply On.atom
    exact eq_of_subset_of_card_le ht.1 (by rw [card_image_iff.mpr (by assumption), ht.2])
  · exact On.zero

lemma proj_exists {z : Chain V} {s : Finset W} {f : V → W}
    (h : proj f z = atom s) :
    ∃ t ∈ z.support, Set.InjOn f ↑t := by
  by_contra! hn
  apply atom_not_zero s
  rw [← h, ← decompose z, map_sum]
  apply sum_eq_zero
  intro t ht
  rw [map_smul, proj_atom, if_neg (hn t ht), smul_zero]

end Tuza.Rainbow

