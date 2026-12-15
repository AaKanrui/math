import TuzaLean.LightComponent

/-!
# Only a light position can receive a charge

At the receiving position no source touches the original root. If any
other residual triangle touched it, the rotated component would yield
a strictly better packing by the incidence test.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P Q S U : Finset (Finset V)} {J W q F R Y : Finset V} {g e t : Sym2 V}

theorem Charge.root_clear (w : Charge G O A P J W q g e t) (h : Optimal G O A P)
    (hr : R ∈ O) (hm : Meet G R J) : Disjoint (triangleEdges G R) (edges G P) := by
  obtain ⟨_,L,hl,hlq⟩ := mem_touched_iff.mp w.link
  have hs := sources h
  obtain ⟨S,U,c⟩ := component_exists h.outer hs.pack hs.avoid hs.two w.source hl hlq.symm
  obtain ⟨F,hf⟩ := w.hasPage
  have hp := w.toTagged.pivot h c hr hm hf
  refine disjoint_left.mpr ?_
  intro i hi hi'
  obtain ⟨Y,hy,he⟩ := mem_edges.mp hi'
  have hyR : Meet G R Y := meet_iff.mpr ⟨i,hi,he⟩
  have hn : Y ∉ P.filter (TwoBlue G O) := fun hh =>
    Packing.nonmeeting w.untouched.2 (mem_touch_single.mpr ⟨hr,hm⟩) hh hyR
  have hyq : Y ≠ q := fun eq => hn (eq.symm ▸ w.source)
  have hy' := mem_erase.mpr ⟨hyq,hy⟩
  have hY : Disjoint (edges G (P.filter (TwoBlue G O))) (triangleEdges G Y) := by
    refine disjoint_left.mpr ?_
    intro a ha ha'
    obtain ⟨T,ht,hh⟩ := mem_edges.mp ha
    exact hn (h.pack.unique_edge (mem_filter.mp ht).1 hy hh ha' ▸ ht)
  have h₂ : Disjoint (triangleEdges G W) (triangleEdges G Y) :=
    (w.toTagged.misses_rest h).symm.mono_right (fun _ hyE => mem_edges.mpr ⟨Y,hy',hyE⟩)
  have h₃ : Disjoint (triangleEdges G F) (triangleEdges G Y) :=
    (free_misses h.pack w.toTagged.owner hf).symm.mono_right
      (fun _ hyE => mem_edges.mpr ⟨Y,hy',hyE⟩)
  have ht := h.pack.1 _ hy
  apply hp.excludes h ht hyR _ h₃
  · exact (rotate_budget h.outer.roots c.roots
      (hY.mono_left (edges_mono ((erase_subset q S).trans c.sub))) h₂).trans
      ((card_le_card inter_subset_left).trans (triangleEdges_card_le_three ht))
  rw [edges_union,disjoint_union_left]
  exact ⟨Packing.avoids_member h.avoid hy,hY.mono_left (edges_mono sdiff_subset)⟩

theorem Charge.light (w : Charge G O A P J W q g e t) (h : Optimal G O A P) :
    J ∈ lightPages G O A P := by
  refine mem_filter.mpr ⟨w.page,?_⟩
  intro R hr hm
  have hd := w.root_clear h hr hm
  obtain ⟨s₀,hs,hj⟩ := meet_iff.mp hm
  have ht : s₀ ∈ triangleEdges G J ∩ edges G O :=
    mem_inter.mpr ⟨hj,mem_edges.mpr ⟨R,hr,hs⟩⟩
  refine card_eq_one.mpr ⟨s₀,eq_singleton_iff_unique_mem.mpr
    ⟨mem_inter.mpr ⟨hs,edges_mono subset_union_left (mem_edges.mpr ⟨J,w.page,hj⟩)⟩,?_⟩⟩
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_inter.mp hi
  rw [edges_union] at hi'
  obtain ⟨L,hl,hL⟩ := mem_edges.mp ((mem_union.mp hi').resolve_right (disjoint_left.mp hd hi))
  have he := h.outer.page_unique hr hl w.page (meet_iff.mpr ⟨i,hi,hL⟩) hm
  subst L
  exact card_le_one.mp (h.outer.blue _ w.page).le _
    (mem_inter.mpr ⟨hL,mem_edges.mpr ⟨R,hr,hi⟩⟩) _ ht

theorem sites_light (h : Optimal G O A P) : sites G O A P ⊆ lightPages G O A P := by
  intro J hj
  obtain ⟨W,q,g,e,t,w⟩ := (mem_filter.mp hj).2
  exact w.light h

#print axioms Charge.root_clear
#print axioms sites_light
end Tuza.Boundary
