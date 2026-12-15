import TuzaLean.Threats
import TuzaLean.PrivateFaces

/-!
# Classification of threats after opening the light pages

Flip every page that the uncovered triangle meets. The triangle now
avoids the new pages. Hall's obstruction supplies an edge on an unpaired
root. Optimality supplies a distinct edge in P, which cannot have been
blue. These edges together with a removed gate already exhaust the triangle.
-/

noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A S P : Finset (Finset V)}
  {R J T U W : Finset V} {g f e : Sym2 V}

theorem Optimal.threat (h : Optimal G O A P) (hw : G.IsNClique 3 W)
    (ha : ¬ Disjoint (triangleEdges G W) (edges G A))
    (hb : Disjoint (triangleEdges G W) (edges G O ∩ edges G (A ∪ P)))
    (hpos : ∀ J ∈ A, Meet G J W → ∀ R ∈ O, Meet G R J →
      OneBlue G (A ∪ P) R ∧ ¬ Meet G R W) :
    ∃ J g f e, Threat G O A P J W g f e := by
  let S := touched G A {W}
  have hs : S ⊆ lightPages G O A P := by
    intro J hj
    obtain ⟨hJ,hm⟩ := mem_touch_single.mp hj
    exact mem_filter.mpr ⟨hJ,fun R hr hrj => (hpos J hJ hm R hr hrj).1⟩
  have h' := h.flip_light hs
  have hd : Disjoint (edges G (backs G O A S)) (triangleEdges G W) := by
    rw [backs,edges_union,disjoint_union_left]
    constructor
    · exact disjoint_left.mpr fun i hi hw' => by
        obtain ⟨J,hj,he⟩ := mem_edges.mp hi
        obtain ⟨hJ,hn⟩ := mem_sdiff.mp hj
        exact hn (mem_touch_single.mpr ⟨hJ,meet_iff.mpr ⟨i,he,hw'⟩⟩)
    · exact disjoint_left.mpr fun i hi hw' => by
        obtain ⟨R,hr,he⟩ := mem_edges.mp hi
        obtain ⟨ho,J,hj,hm⟩ := mem_touched_iff.mp hr
        obtain ⟨hJ,hJw⟩ := mem_touch_single.mp hj
        exact (hpos J hJ hJw R ho hm).2 (meet_iff.mpr ⟨i,he,hw'⟩)
  have hu := h'.outer.unpaired_hall (Packing.single hw) (by simpa using hd)
  rw [card_singleton] at hu
  obtain ⟨U,hU⟩ := card_pos.mp hu
  obtain ⟨ht,hn⟩ := mem_sdiff.mp hU
  obtain ⟨ho,hm⟩ := mem_touch_single.mp ht
  have hUr : U ∈ O \ touched G O A := by
    rw [← h.outer.flip_unpaired (hs.trans light_subset)]
    exact mem_sdiff.mpr ⟨ho,hn⟩
  obtain ⟨f,hf,hfw⟩ := meet_iff.mp hm
  have hfr : f ∈ edges G (O \ touched G O A) := mem_edges.mpr ⟨U,hUr,hf⟩
  have hfb : f ∈ edges G O := edges_mono sdiff_subset hfr
  have hfp : f ∉ edges G P := fun hp =>
    disjoint_left.mp hb hfw (mem_inter.mpr ⟨hfb,edges_mono subset_union_right hp⟩)
  obtain ⟨g,hgw,hg⟩ := not_disjoint_iff.mp ha
  obtain ⟨J,hj,hgj⟩ := mem_edges.mp hg
  have hgr : g ∉ edges G O := fun hg' =>
    disjoint_left.mp hb hgw (mem_inter.mpr ⟨hg',edges_mono subset_union_left hg⟩)
  obtain ⟨e,hew,he⟩ := not_disjoint_iff.mp (h'.hits_triangle hw)
  rw [edges_union] at he
  have hep : e ∈ edges G P := (mem_union.mp he).resolve_left (disjoint_right.mp hd hew)
  have her : e ∉ edges G O := fun he' =>
    disjoint_left.mp hb hew (mem_inter.mpr ⟨he',edges_mono subset_union_right hep⟩)
  refine ⟨J,g,f,e,hw,hj,fun R hr hR =>
    (hpos _ hj (meet_iff.mpr ⟨g,hgj,hgw⟩) R hr hR).1,hgj,hgr,hfr,hfp,hep,her,?_⟩
  have hgf : g ≠ f := fun he => hgr (he.symm ▸ hfb)
  have hge : g ≠ e := fun he => disjoint_left.mp h.avoid hg (he.symm ▸ hep)
  have hfe : f ≠ e := fun he => hfp (he.symm ▸ hep)
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hgw (insert_subset hfw (singleton_subset_iff.mpr hew))
  · exact (triangleEdges_card_le_three hw).trans (by simp [hgf,hge,hfe])

theorem three_blue_all (ht : G.IsNClique 3 T) (hb : ThreeBlue G O T) :
    triangleEdges G T ⊆ edges G O :=
  inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left
    ((triangleEdges_card_le_three ht).trans hb.ge))

theorem Threat.source (t : Threat G O A P J W g f e) (h : Optimal G O A P) :
    ∃ T ∈ P.filter (TwoBlue G O), e ∈ triangleEdges G T := by
  obtain ⟨T,ht,he⟩ := mem_edges.mp t.base
  have hb := (h.classification T ht).resolve_right
    (fun hb => t.red (three_blue_all (h.pack.1 _ ht) hb he))
  exact ⟨T,mem_filter.mpr ⟨ht,hb⟩,he⟩

theorem Threat.disjoint_rest (t : Threat G O A P J W g f e) (h : Optimal G O A P)
    (ht : T ∈ P) (he : e ∈ triangleEdges G T) :
    Disjoint (triangleEdges G W) (edges G (P.erase T)) := by
  refine disjoint_left.mpr ?_
  intro i hi hp
  obtain ⟨U,hu,hU⟩ := mem_edges.mp hp
  obtain ⟨hne,hpu⟩ := mem_erase.mp hu
  have eq := t.on_residual h hi (mem_edges.mpr ⟨U,hpu,hU⟩)
  exact hne (h.pack.unique_edge hpu ht (eq ▸ hU) he)

theorem Threat.disjoint (t : Threat G O A P J W g f e) (h : Optimal G O A P)
    {J' W' : Finset V} {g' f' e' : Sym2 V} (t' : Threat G O A P J' W' g' f' e')
    (hj : J ≠ J') (hf : f ≠ f') (he : e ≠ e') :
    Disjoint (triangleEdges G W) (triangleEdges G W') := by
  refine disjoint_left.mpr ?_
  intro i hi hi'
  rw [t.shape] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · have eq := t'.on_page h hi' (mem_edges.mpr ⟨_,t.page,t.gate⟩)
    exact hj (h.outer.pages.unique_edge t.page t'.page (eq ▸ t.gate) t'.gate)
  · exact hf (t'.on_root hi' t.blue)
  · exact he (t'.on_residual h hi' t.base)

end Tuza
