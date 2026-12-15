import TuzaLean.LightSites
import TuzaLean.ChargedThreat
import TuzaLean.Retained

/-!
# Opening an opposite at a different light position

Flip every page containing the prospective opposite edge c. These
pages are light because c was not retained. The original boundary
triangle and its free page still have their original roles. After
exchanging the boundary page, the alternate triangle avoids the
resulting pages; hence c must now be blue.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P S : Finset (Finset V)} {J W q F R T : Finset V} {g e t a b c : Sym2 V}

theorem root_stays (ho : Outer G O A) (hs : S ⊆ A) (hj : J ∈ A) (hn : J ∉ S)
    (hr : R ∈ O) (hm : Meet G R J) : R ∈ O \ touched G O S := by
  refine mem_sdiff.mpr ⟨hr,?_⟩
  intro hh
  obtain ⟨_,L,hl,hh⟩ := mem_touched_iff.mp hh
  exact hn (ho.page_unique hr (hs hl) hj hh hm ▸ hl)

theorem gate_stays (ho : Outer G O A) (hs : S ⊆ A) (hj : J ∈ A) (hn : J ∉ S)
    (ha : a ∈ triangleEdges G J) (hr : a ∉ edges G O) : a ∉ edges G (turned G O S) := by
  have h₀ : a ∈ edges G (A \ S) := mem_edges.mpr ⟨J,mem_sdiff.mpr ⟨hj,hn⟩,ha⟩
  rw [turned,edges_union]
  exact fun he => (mem_union.mp he).elim (fun hi => hr (edges_mono sdiff_subset hi))
    (disjoint_left.mp (ho.pages.cut hs) h₀)

theorem Raw.flip_other (w : Raw G O A P J W g e t) (ho : Outer G O A)
    (hs : S ⊆ A) (hn : J ∉ S) : Raw G (turned G O S) (backs G O A S) P J W g e t := by
  refine ⟨w.tri,mem_union_left _ (mem_sdiff.mpr ⟨w.page,hn⟩),w.gate,
    gate_stays ho hs w.page hn w.gate w.gateRed,?_,?_,?_,w.extP,w.shape⟩
  · rw [ho.flip_unpaired hs]; exact w.unpaired
  · rw [backs,edges_union]
    exact fun he => (mem_union.mp he).elim (fun hi => w.extA (edges_mono sdiff_subset hi))
      (fun hi => w.extO (edges_mono touched_subset hi))
  rw [turned,edges_union]
  exact fun he => (mem_union.mp he).elim (fun hi => w.extO (edges_mono sdiff_subset hi))
    (fun hi => w.extA (edges_mono hs hi))

theorem Tagged.free_flip (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (hf : FreePage G O A P q F) (hs : S ⊆ A) (hn : J ∉ S) :
    Sources G (turned G O S) (backs G O A S) {F} := by
  obtain ⟨R,hr,hm⟩ := position h.outer w.page
  have hu := root_stays h.outer hs w.page hn hr hm
  have hp : R ∈ touched G O A := mem_touched_iff.mpr ⟨hr,J,w.page,hm⟩
  have hL := (h.outer.link_card hf.1 hf.2.2.1 hf.2.1 hp (w.free_meets h hf hr hm)).2.1
  apply (Sources.single hf.1 hf.2.2.1 hf.2.1).flip hs
  rw [edges_singleton]
  refine disjoint_left.mpr ?_
  intro i hi hf'
  obtain ⟨Y,hy,he⟩ := mem_edges.mp hi
  have hy' : Y ∈ touched G O {F} ∩ touched G O A := mem_inter.mpr
    ⟨mem_touch_single.mpr ⟨touched_subset hy,meet_iff.mpr ⟨i,he,hf'⟩⟩,touched_mono_right hs hy⟩
  rw [hL,mem_singleton] at hy'
  exact (mem_sdiff.mp hu).2 (hy' ▸ hy)

/-- Choose all pages incident with c (at most one). No case split on
whether the edge originally belonged to an outer page is necessary. -/
theorem clear_opposite (hc : c ∉ retained G O A P) (hj : c ∉ triangleEdges G J) :
    ∃ S ⊆ lightPages G O A P, J ∉ S ∧ c ∉ edges G (backs G O A S) := by
  let S := A.filter (fun T => c ∈ triangleEdges G T)
  refine ⟨S,?_,fun hi => hj (mem_filter.mp hi).2,?_⟩
  · intro T ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    by_contra hn
    exact hc (mem_union_left _ (mem_union_left _
      (mem_edges.mpr ⟨T,mem_sdiff.mpr ⟨ht,hn⟩,he⟩)))
  rw [backs,edges_union]
  intro hx
  rcases mem_union.mp hx with hh|hh
  · obtain ⟨T,ht,he⟩ := mem_edges.mp hh
    exact (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1,he⟩)
  have hco := edges_mono touched_subset hh
  obtain ⟨R,hr,_⟩ := mem_edges.mp hh
  obtain ⟨_,T,ht,_⟩ := mem_touched_iff.mp hr
  have hca := mem_edges.mpr (show ∃ L ∈ A, c ∈ triangleEdges G L from ⟨T,mem_filter.mp ht⟩)
  exact hc (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hca,hco⟩)))

theorem Raw.exchange_page (w : Raw G O A P J W g e t) (ho : Outer G O A) :
    Outer G O (A.erase J ∪ {W}) ∧ (A.erase J ∪ {W}).card = A.card := by
  have ha := ho.pages.of_subset (erase_subset J _)
  have hd : Disjoint (edges G (A.erase J)) (triangleEdges G W) := by
    refine disjoint_left.mpr ?_
    intro i hi hw
    obtain ⟨L,hl,he⟩ := mem_edges.mp hi
    exact (w.atGate ho).isolated L (mem_erase.mp hl).2 (mem_erase.mp hl).1
      (meet_iff.mpr ⟨i,he,hw⟩)
  refine ⟨⟨ho.roots,ho.max,ha.union (Packing.single w.tri) (by simpa using hd),?_⟩,
    (add_card ha hd).trans (card_erase_add_one w.page)⟩
  intro T ht
  rcases mem_union.mp ht with ht|ht
  · exact ho.blue _ (mem_erase.mp ht).2
  rw [mem_singleton.mp ht]
  exact w.one

theorem gate_avoids (ho : Outer G O A) (hj : J ∈ A)
    (ht : triangleEdges G T = {a,b,c})
    (ha : a ∈ triangleEdges G J) (hb : b ∉ edges G A) (hc : c ∉ edges G A) :
    Disjoint (edges G (A.erase J)) (triangleEdges G T) := by
  refine disjoint_left.mpr ?_
  intro i hi ht'
  have hi' := edges_mono (erase_subset _ _) hi
  rw [ht,mem_insert,mem_insert,mem_singleton] at ht'
  rcases ht' with rfl|rfl|rfl
  · obtain ⟨L,hl,he⟩ := mem_edges.mp hi
    exact (mem_erase.mp hl).1 (ho.pages.unique_edge (mem_erase.mp hl).2 hj he ha)
  · exact hb hi'
  exact hc hi'

theorem leftover_blue (h : Optimal G O A P) {B C : Finset (Finset V)} (ho : Outer G B C)
    (hcard : C.card = A.card) (hT : G.IsNClique 3 T) (ht : triangleEdges G T = {a,b,c})
    (hA : Disjoint (edges G C) (triangleEdges G T))
    (har : a ∉ edges G B) (hbo : b ∈ edges G B) :
    c ∈ edges G B ∧ TwoBlue G B T := by
  have hne : b ≠ c := by
    rintro rfl
    have hc := triangleEdges_card_eq_three hT
    rw [ht,insert_eq_of_mem (mem_singleton_self b)] at hc
    have h₀ : ({a,b} : Finset (Sym2 V)).card ≤ 2 := card_le_two
    omega
  have hc : c ∈ edges G B := by
    by_contra hn
    have h1 : OneBlue G B T := by
      refine card_eq_one.mpr ⟨b,eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr
        ⟨by simp [ht],hbo⟩,?_⟩⟩
      intro i hi
      obtain ⟨hi,hm⟩ := mem_inter.mp hi
      rw [ht,mem_insert,mem_insert,mem_singleton] at hi
      rcases hi with rfl|he|rfl
      · exact (har hm).elim
      · exact he
      exact (hn hm).elim
    have h' : Outer G B (C ∪ {T}) := by
      refine ⟨ho.roots,ho.max,ho.pages.union (Packing.single hT) (by simpa using hA),?_⟩
      intro Y hy
      rcases mem_union.mp hy with hy|hy
      · exact ho.blue _ hy
      rw [mem_singleton.mp hy]
      exact h1
    have hh := h.outerMax h'
    rw [add_card ho.pages hA,hcard] at hh
    omega
  exact ⟨hc,two_of_shape ht har hbo hc hne⟩

end Tuza.Boundary
