import TuzaLean.Pages

/-!
# Grouping roots into regions

An outer packing is in bijection with the set of roots it meets.
For any further packing avoiding that outer packing, Hall's inequality
continues to hold after the paired roots are deleted. Consequently a
triangle meeting just one unpaired root cannot compete for that root with
another such triangle. This applies to both four- and six-face regions.
-/

noncomputable section

namespace Tuza

open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T R U W : Finset V}
  {O A B P Q S : Finset (Finset V)} {e : Sym2 V} {k : ℕ}

theorem mem_touched_iff : T ∈ touched G P Q ↔ T ∈ P ∧ ∃ U ∈ Q, Meet G T U := by
  rw [mem_touched, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨ht,e,he,hf⟩
    obtain ⟨U,hu,hU⟩ := mem_edges.mp hf
    exact ⟨ht,U,hu, meet_iff.mpr ⟨e,he,hU⟩⟩
  rintro ⟨ht,U,hu,hm⟩
  obtain ⟨e,he,hf⟩ := meet_iff.mp hm
  exact ⟨ht,e,he,mem_edges.mpr ⟨U,hu,hf⟩⟩

@[simp] theorem mem_touch_single : T ∈ touched G P {U} ↔ T ∈ P ∧ Meet G T U := by
  simp only [mem_touched,edges_singleton,Meet]

theorem touched_union : touched G O (P ∪ Q) = touched G O P ∪ touched G O Q := by
  ext T
  simp only [mem_touched, edges_union, Finset.disjoint_union_right, Finset.mem_union]
  tauto

theorem touched_single_in (hP : Packing G P) (hu : U ∈ P) :
    touched G P {U} = {U} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_touch_single.mpr ⟨hu,?_⟩,?_⟩
  · obtain ⟨e,h⟩ := triangleEdges_nonempty (hP.1 _ hu)
    exact meet_iff.mpr ⟨e,h,h⟩
  intro T ht
  obtain ⟨hp,hm⟩ := mem_touch_single.mp ht
  by_contra hn
  exact hm (hP.edges_disjoint hp hu hn)

theorem touched_le_blue (hO : Packing G O) :
    (touched G O {T}).card ≤ (triangleEdges G T ∩ edges G O).card := by
  have hex (R : Finset V) (hr : R ∈ touched G O {T}) :
      ∃ e ∈ triangleEdges G R, e ∈ triangleEdges G T :=
    meet_iff.mp (mem_touch_single.mp hr).2
  rcases (touched G O {T}).eq_empty_or_nonempty with hh|hh
  · rw [hh]
    simp
  obtain ⟨R, hr⟩ := hh
  haveI : Nonempty (Sym2 V) := ⟨(hex R hr).choose⟩
  choose! g hg hf using hex
  refine Finset.card_le_card_of_injOn g (fun R hr =>
    Finset.mem_inter.mpr ⟨hf _ hr, mem_edges.mpr ⟨R,touched_subset hr,hg R hr⟩⟩) ?_
  intro R hr U hu h
  by_contra hn
  exact Finset.disjoint_left.mp (hO.edges_disjoint (touched_subset hr) (touched_subset hu) hn)
    (hg R hr) (h.symm ▸ hg U hu)

/-- All assumptions for choosing pages at roots, without any maximality of A. -/
structure Outer (G : SimpleGraph V) (O A : Finset (Finset V)) : Prop where
  roots : Packing G O
  max : ∀ P, Packing G P → P.card ≤ O.card
  pages : Packing G A
  blue : ∀ T ∈ A, OneBlue G O T

theorem Outer.roots_of_page (h : Outer G O A) (ht : T ∈ A) :
    (touched G O {T}).card = 1 :=
  le_antisymm (touched_le_blue h.roots |>.trans (h.blue T ht).le)
    (by simpa only [Finset.card_singleton] using h.roots.hall h.max (Packing.single (h.pages.1 _ ht)))

theorem Outer.card_paired (h : Outer G O A) : (touched G O A).card = A.card := by
  have he : touched G O A = A.biUnion (fun T => touched G O {T}) := by
    ext R
    simp only [mem_touched_iff, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨ho,T,ht,hm⟩
      exact ⟨T,ht,ho,hm⟩
    rintro ⟨T,ht,ho,hm⟩
    exact ⟨ho,T,ht,hm⟩
  refine le_antisymm ?_ (h.roots.hall h.max h.pages)
  rw [he]
  exact Finset.card_biUnion_le_card_mul A _ 1 (fun T ht => (h.roots_of_page ht).le)
    |>.trans (by simp)

theorem Outer.page_unique (h : Outer G O A) (hr : R ∈ O)
    (ht : T ∈ A) (hu : U ∈ A) (hm : Meet G R T) (hm' : Meet G R U) : T = U := by
  have ht' : touched G O {T} = {R} := by
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_touch_single.mpr ⟨hr,hm⟩,
      fun _ hT => Finset.card_le_one.mp (h.roots_of_page ht).le _ hT _
        (mem_touch_single.mpr ⟨hr,hm⟩)⟩
  have hu' : touched G O {U} = {R} := by
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_touch_single.mpr ⟨hr,hm'⟩,
      fun _ hU => Finset.card_le_one.mp (h.roots_of_page hu).le _ hU _
        (mem_touch_single.mpr ⟨hr,hm'⟩)⟩
  by_contra hn
  have hh := h.roots.hall h.max (h.pages.of_subset
    (show ({T} ∪ {U} : Finset (Finset V)) ⊆ A from
      Finset.union_subset (Finset.singleton_subset_iff.mpr ht)
        (Finset.singleton_subset_iff.mpr hu)))
  rw [touched_union,ht',hu',Finset.union_idempotent,Finset.card_singleton,
    show ({T} ∪ {U} : Finset (Finset V)) = {T,U} by ext; simp,Finset.card_pair hn] at hh
  omega

/-- Deleting all paired positions from the supply of roots still leaves
enough distinct roots for an arbitrary packing disjoint from the pages. -/
theorem Outer.unpaired_hall (h : Outer G O A) (hQ : Packing G Q)
    (hd : Disjoint (edges G A) (edges G Q)) :
    Q.card ≤ (touched G O Q \ touched G O A).card := by
  have hh := h.roots.hall h.max (h.pages.union hQ hd)
  have hd' : Disjoint (touched G O A) (touched G O Q \ touched G O A) :=
    Finset.disjoint_left.mpr (fun _ he hf => (Finset.mem_sdiff.mp hf).2 he)
  rw [Finset.card_union_of_disjoint (h.pages.disjoint_of_edges hd), touched_union,
    ← Finset.union_sdiff_self_eq_union,
    Finset.card_union_of_disjoint hd', h.card_paired] at hh
  omega

/-- Number of blue edges of a source. -/
def TwoBlue (G : SimpleGraph V) (O : Finset (Finset V)) (T : Finset V) : Prop :=
  (triangleEdges G T ∩ edges G O).card = 2

theorem Outer.link_card (h : Outer G O A) (ht : G.IsNClique 3 T)
    (hblue : TwoBlue G O T) (havoid : Disjoint (edges G A) (triangleEdges G T))
    (hr : R ∈ touched G O A) (hm : Meet G R T) :
    (touched G O {T}).card = 2 ∧
    (touched G O {T} ∩ touched G O A) = {R} ∧
    (touched G O {T} \ touched G O A).card = 1 := by
  have htotal := (touched_le_blue (T := T) h.roots).trans hblue.le
  have hp := h.unpaired_hall (Packing.single ht) (by simpa using havoid)
  rw [Finset.card_singleton] at hp
  have hmem : R ∈ touched G O {T} ∩ touched G O A :=
    Finset.mem_inter.mpr ⟨mem_touch_single.mpr ⟨touched_subset hr,hm⟩,hr⟩
  have hpos := Finset.card_pos.mpr ⟨_,hmem⟩
  have hsum := Finset.card_sdiff_add_card_inter (touched G O {T}) (touched G O A)
  refine ⟨by omega, Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem,?_⟩,by omega⟩
  intro U hu
  exact Finset.card_le_one.mp (by omega) _ hu _ hmem

theorem Outer.double_card (h : Outer G O A) (ht : G.IsNClique 3 T)
    (havoid : Disjoint (edges G A) (triangleEdges G T))
    (htwo : (touched G O {T} ∩ touched G O A).card = 2) :
    (touched G O {T}).card = 3 ∧
    (touched G O {T} \ touched G O A).card = 1 := by
  have htotal := (touched_le_blue (T := T) h.roots).trans
    ((Finset.card_le_card Finset.inter_subset_left).trans (triangleEdges_card_le_three ht))
  have hp := h.unpaired_hall (Packing.single ht) (by simpa using havoid)
  rw [Finset.card_singleton] at hp
  have hsum := Finset.card_sdiff_add_card_inter (touched G O {T}) (touched G O A)
  omega

theorem Outer.unpaired_unique (h : Outer G O A) (hQ : Packing G Q)
    (havoid : Disjoint (edges G A) (edges G Q))
    (ht : T ∈ Q) (hu : U ∈ Q)
    (hT : (touched G O {T} \ touched G O A).card = 1)
    (hU : (touched G O {U} \ touched G O A).card = 1)
    (hr : R ∈ O) (hn : R ∉ touched G O A) (hm : Meet G R T) (hm' : Meet G R U) :
    T = U := by
  have hsmall (W : Finset V) (hw : (touched G O {W} \ touched G O A).card = 1)
      (hh : Meet G R W) : touched G O {W} \ touched G O A = {R} := by
    have ha : R ∈ touched G O {W} \ touched G O A :=
      Finset.mem_sdiff.mpr ⟨mem_touch_single.mpr ⟨hr,hh⟩,hn⟩
    exact Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ha,fun _ hZ => Finset.card_le_one.mp hw.le _ hZ _ ha⟩
  by_contra hne
  have hs : ({T} ∪ {U} : Finset (Finset V)) ⊆ Q :=
    Finset.union_subset (Finset.singleton_subset_iff.mpr ht) (Finset.singleton_subset_iff.mpr hu)
  have hstat := h.unpaired_hall (hQ.of_subset hs) (Disjoint.mono_right (edges_mono hs) havoid)
  rw [touched_union, Finset.union_sdiff_distrib, hsmall T hT hm, hsmall U hU hm',
    Finset.union_idempotent, Finset.card_singleton,
    show ({T} ∪ {U} : Finset (Finset V)) = {T,U} by ext; simp, Finset.card_pair hne] at hstat
  omega

#print axioms Outer.page_unique
#print axioms Outer.unpaired_hall
#print axioms Outer.link_card
#print axioms Outer.double_card
#print axioms Outer.unpaired_unique

end Tuza
