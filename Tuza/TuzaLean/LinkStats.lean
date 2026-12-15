import TuzaLean.BoundaryTag
import TuzaLean.FaceStats

/-!
# Bijection between links and touched paired roots

Root uniqueness for a given link is Hall's bound. Link uniqueness for
a given root uses a different exchange: reverse the position and put two
purported links into the outer packing in place of a single back page.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {R J q q' : Finset V}

/-- A link to the flipped root loses at least one of its two blue gates,
and cannot lose both because the new root packing is maximum. -/
theorem flipped_link (h : Optimal G O A P) (hj : J ∈ A)
    (hr : R ∈ O) (hm : Meet G R J) (hq : q ∈ P.filter (TwoBlue G O))
    (hqr : Meet G R q) : OneBlue G (turned G O {J}) q := by
  obtain ⟨hp,hb⟩ := mem_filter.mp hq
  have hd := Packing.avoids_member h.avoid hp
  have hs := singleton_subset_iff.mpr hj
  have hn := (h.outer.flip hs).no_all_red (h.pack.1 q hp)
  have he : triangleEdges G q ∩ edges G (turned G O {J}) ⊂
      triangleEdges G q ∩ edges G O := by
    rw [turned,edges_union,paired_eq h.outer hj hr hm]
    have hjq : ∀ ⦃e⦄, e ∈ triangleEdges G q → e ∉ edges G {J} :=
      fun _ he h' => disjoint_left.mp hd (edges_mono hs h') he
    constructor
    · intro i hi
      obtain ⟨he,hu⟩ := mem_inter.mp hi
      exact mem_inter.mpr ⟨he,edges_mono sdiff_subset
        ((mem_union.mp hu).resolve_right (hjq he))⟩
    intro hsub
    obtain ⟨e,he,hq'⟩ := meet_iff.mp hqr
    have hr' := mem_edges.mpr ⟨R,mem_singleton_self R,he⟩
    have hu := (mem_inter.mp (hsub (mem_inter.mpr ⟨hq',edges_mono
      (singleton_subset_iff.mpr hr) hr'⟩))).2
    exact disjoint_left.mp (h.outer.roots.cut (singleton_subset_iff.mpr hr))
      ((mem_union.mp hu).resolve_right (hjq hq')) hr'
  have ht := card_lt_card he
  unfold TwoBlue at hb
  unfold OneBlue
  omega

theorem link_unique (h : Optimal G O A P) (hr : R ∈ touched G O A)
    (hq : q ∈ P.filter (TwoBlue G O)) (hq' : q' ∈ P.filter (TwoBlue G O))
    (hm : Meet G R q) (hm' : Meet G R q') : q = q' := by
  by_contra hn
  obtain ⟨ho,J,hj,hj'⟩ := mem_touched_iff.mp hr
  have hs := singleton_subset_iff.mpr hj
  have hf := h.outer.flip hs
  have hp : ({q,q'} : Finset (Finset V)) ⊆ P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨(mem_filter.mp hq).1,(mem_filter.mp hq').1⟩
  have hd := h.avoid.mono (edges_mono (sdiff_subset (t := {J}))) (edges_mono hp)
  have ha := h.outer.pages.of_subset (sdiff_subset (t := {J}))
  have hnew : Outer G (turned G O {J}) ((A \ {J}) ∪ {q,q'}) := by
    refine ⟨hf.roots,hf.max,ha.union (h.pack.of_subset hp) hd,?_⟩
    intro T ht
    rcases mem_union.mp ht with ht|ht
    · exact hf.blue _ (mem_union_left _ ht)
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact flipped_link h hj ho hj' hq hm
    · exact flipped_link h hj ho hj' hq' hm'
  have hbad := h.outerMax hnew
  rw [card_union_of_disjoint (ha.disjoint_of_edges hd),card_pair hn] at hbad
  have he := card_sdiff_add_card_eq_card hs
  rw [card_singleton] at he
  omega

theorem links_card (h : Optimal G O A P) :
    (links G O A P).card = FaceStats.u G O A P := by
  let X := touched G (touched G O A) (P.filter (TwoBlue G O))
  have hex (R : Finset V) (hr : R ∈ X) :
      ∃ q ∈ P.filter (TwoBlue G O), Meet G R q := (mem_touched_iff.mp hr).2
  choose! f hf hm using hex
  have he : X.image f = links G O A P := by
    ext T
    constructor
    · intro ht
      obtain ⟨R,hr,rfl⟩ := mem_image.mp ht
      exact mem_touched_iff.mpr ⟨hf R hr,R,touched_subset hr,(hm _ hr).symm⟩
    intro ht
    obtain ⟨hq,R,hr,hq'⟩ := mem_touched_iff.mp ht
    have hr' : R ∈ X := mem_touched_iff.mpr ⟨hr,T,hq,hq'.symm⟩
    exact mem_image.mpr ⟨R,hr',link_unique h hr (hf _ hr') hq (hm _ hr') hq'.symm⟩
  have hchar (R) (hr : R ∈ X) :
      touched G O {f R} ∩ touched G O A = {R} := by
    obtain ⟨hp,ht⟩ := mem_filter.mp (hf R hr)
    exact (h.outer.link_card (h.pack.1 _ hp) ht (Packing.avoids_member h.avoid hp)
      (touched_subset hr) (hm _ hr)).2.1
  rw [← he]
  apply card_image_of_injOn
  intro R hr J hj heq
  have hh := hchar R hr
  rw [heq,hchar J hj,singleton_inj] at hh
  exact hh.symm

theorem privateLinks_eq (h : Optimal G O A P) :
    privateLinks G O A (A ∪ P) =
      (links G O A P).filter (fun T => ∃ m, Marked.Private G O (A ∪ P) m ∧ m.owner = T) := by
  rw [h.outer.privateLinks_eq]
  ext T
  simp only [mem_filter,links,mem_touched_iff,and_assoc]
  constructor
  · rintro ⟨hq,hb,⟨R,hr,hw,hm⟩,hp⟩
    exact ⟨hq,hb,⟨R,hr,hw,hm.symm⟩,hp⟩
  rintro ⟨hq,hb,⟨R,hr,hw,hm⟩,hp⟩
  exact ⟨hq,hb,⟨R,hr,hw,hm.symm⟩,hp⟩

/-- Uncharged links. This counts the remaining basis of the matching
argument exactly; no vertex-count-to-source-count estimate is needed. -/
def x (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  (links G O A P \ charged G O A P).card

theorem x_add_charged (h : Optimal G O A P) :
    x G O A P + (charged G O A P).card = FaceStats.u G O A P := by
  rw [← links_card h]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

#print axioms link_unique
#print axioms links_card
#print axioms privateLinks_eq

end Tuza.Boundary
