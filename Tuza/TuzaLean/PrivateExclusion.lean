import TuzaLean.Classification
import TuzaLean.HingeFamily

/-!
# A private base is never demanded by a threat

The private tetrahedron offers two faces avoiding its old base. A blue
root cannot meet both: it uses at most one edge in the tetrahedron, and
the only common edge of those faces is red. One of these faces therefore
survives the switch alongside the threat, contradicting source optimality.
-/

noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A S P Q : Finset (Finset V)}
  {R J T U W : Finset V} {g f e : Sym2 V}

/-- A source cannot be replaced by two admissible disjoint triangles. -/
theorem Optimal.no_source_pair (h : Optimal G O A P)
    (hp : Packing G Q) (hd : Disjoint (edges G A) (edges G Q))
    (hq : ∀ T ∈ Q, TwoBlue G O T)
    (hl : (P.filter (TwoBlue G O)).card ≤ Q.card + 1)
    (hw : G.IsNClique 3 W) (hbw : TwoBlue G O W)
    (haw : Disjoint (edges G A) (triangleEdges G W))
    (hqw : Disjoint (edges G Q) (triangleEdges G W))
    (hu : G.IsNClique 3 U) (hbu : TwoBlue G O U)
    (hau : Disjoint (edges G A) (triangleEdges G U))
    (hqu : Disjoint (edges G Q) (triangleEdges G U))
    (hwu : Disjoint (triangleEdges G W) (triangleEdges G U)) : False := by
  have hw₁ : Disjoint (edges G Q) (edges G {W}) := by simpa using hqw
  have hu₁ : Disjoint (edges G (Q ∪ {W})) (edges G {U}) := by
    rw [edges_union,edges_singleton,edges_singleton,disjoint_union_left]
    exact ⟨hqu,hwu⟩
  have p₁ := hp.union (Packing.single hw) hw₁
  have p₂ := p₁.union (Packing.single hu) hu₁
  have hd' : Disjoint (edges G A) (edges G (Q ∪ {W} ∪ {U})) := by
    rw [edges_union,edges_union,edges_singleton,edges_singleton,disjoint_union_right,
      disjoint_union_right]
    exact ⟨⟨hd,haw⟩,hau⟩
  have he := h.bound_sources h.outer rfl p₂ hd' (by
    intro T ht
    simp only [mem_union,mem_singleton] at ht
    rcases ht with (ht|rfl)|rfl
    · exact hq _ ht
    · exact hbw
    · exact hbu)
  rw [card_union_of_disjoint (p₁.disjoint_of_edges hu₁),
    card_union_of_disjoint (hp.disjoint_of_edges hw₁),card_singleton,card_singleton] at he
  omega

theorem Tetra.root_misses_diagonal_face (D : Tetra G O) (ho : Packing G O) (hr : R ∈ O) :
    ∃ a, Disjoint (triangleEdges G R) (triangleEdges G (D.face a a)) := by
  by_contra! hn
  obtain ⟨e,he,hf⟩ := not_disjoint_iff.mp (hn false)
  obtain ⟨f,hg,hh⟩ := not_disjoint_iff.mp (hn true)
  have heq := D.root_unique ho hr he hg (D.face_mem _ _ hf) (D.face_mem _ _ hh)
  subst f
  have hb : e ∈ edges G O := mem_edges.mpr ⟨R,hr,he⟩
  rw [D.face_edges] at hf hh
  simp only [mem_insert,mem_singleton] at hf hh
  rcases hf with hx|hx|hx
  · rcases hh with hy|hy|hy
    · exact Bool.false_ne_true (D.edge_inj (hx.symm.trans hy)).2
    · exact Bool.false_ne_true (D.edge_inj (hx.symm.trans hy)).1
    · exact D.base_red _ _ (hy ▸ hb)
  · rcases hh with hy|hy|hy
    · exact (Ne.symm Bool.false_ne_true) (D.edge_inj (hx.symm.trans hy)).1
    · exact Bool.false_ne_true (D.edge_inj (hx.symm.trans hy)).2
    · exact D.base_red _ _ (hy ▸ hb)
  · exact D.base_red _ _ (hx ▸ hb)

theorem Tetra.red_misses_diagonal (D : Tetra G O) (he : e ∈ triangleEdges G (D.face false true))
    (hr : e ∉ edges G O) (a : Bool) : e ∉ triangleEdges G (D.face a a) := by
  rw [D.face_edges] at he
  simp only [mem_insert,mem_singleton] at he
  rcases he with h|h|h
  · exact False.elim (hr (h.symm ▸ D.edge_blue _ _))
  · exact False.elim (hr (h.symm ▸ D.edge_blue _ _))
  rw [h]
  cases a
  · exact D.base_missing false true
  · rw [D.face_edges]
    simp only [mem_insert,mem_singleton]
    rintro (hg|hg|hg)
    · exact D.base_red false true (hg.symm ▸ D.edge_blue _ _)
    · exact D.base_red false true (hg.symm ▸ D.edge_blue _ _)
    · exact D.base_distinct hg.symm

theorem Threat.misses_alt (t : Threat G O A P J W g f e)
    (D : Tetra G O) (ha : Disjoint D.domain (edges G A))
    (he : e ∈ triangleEdges G (D.face false true)) (a : Bool) :
    Disjoint (triangleEdges G W) (triangleEdges G (D.face a a)) := by
  refine disjoint_left.mpr ?_
  intro i hi hi'
  by_cases heq : e = i
  · exact D.red_misses_diagonal he t.red a (heq.symm ▸ hi')
  have hsub := subset_of_two_edges t.tri heq t.base_in hi
    (D.face_mem _ _ he) (D.face_mem _ _ hi')
  exact disjoint_left.mp ha (Marked.edges_sub hsub t.gate_in) (mem_edges.mpr ⟨_,t.page,t.gate⟩)

theorem Threat.not_private (t : Threat G O A P J W g f e) (h : Optimal G O A P)
    {m : Marked.Mark V} (hp : Marked.Private G O (A ∪ P) m)
    (hm : m.owner ∈ P.filter (TwoBlue G O)) (he : e ∈ triangleEdges G m.owner) : False := by
  obtain ⟨hmP,hmB⟩ := mem_filter.mp hm
  let D := hp.tetra h.combined hmB
  have hbody : D.domain = m.body G := hp.tetra_body _ _
  have howner : D.face false true = m.owner := hp.tetra_owner _ _
  have hD : Disjoint D.domain (edges G (A ∪ P.erase m.owner)) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨U,hu,he'⟩ := mem_edges.mp hi'
    have hU : U ∈ A ∪ P := union_subset_union (Subset.refl _) (erase_subset _ _) hu
    have hne : m.owner ≠ U := by
      rintro rfl
      rcases mem_union.mp hu with hA|hP
      · exact disjoint_left.mp (h.outer.pages.disjoint_of_edges h.avoid) hA hmP
      · exact not_mem_erase _ _ hP
    exact disjoint_left.mp (hp.valid.avoid h.combined hU hne) (hbody ▸ hi) he'
  rw [edges_union,disjoint_union_right] at hD
  obtain ⟨R,hr⟩ := card_eq_one.mp (h.outer.roots_of_page t.page)
  have hR : R ∈ O := touched_subset (show R ∈ touched G O {J} by rw [hr]; simp)
  obtain ⟨a,ha⟩ := D.root_misses_diagonal_face h.outer.roots hR
  let U := D.face a a
  have hUW : Disjoint (triangleEdges G W) (triangleEdges G U) :=
    t.misses_alt D hD.1 (by rwa [howner]) _
  have hUa : Disjoint (triangleEdges G U) (edges G A) := Disjoint.mono_left (D.face_mem a a) hD.1
  have hUr : Disjoint (triangleEdges G U) (edges G (touched G O {J})) := by
    rw [hr,edges_singleton]; exact ha.symm
  have hUs : Disjoint (triangleEdges G U) (edges G {J}) :=
    Disjoint.mono_right (edges_mono (singleton_subset_iff.mpr t.page)) hUa
  have hUb : TwoBlue G (turned G O {J}) U := by
    unfold TwoBlue
    rw [flip_stable hUs hUr]
    exact D.face_source _ _
  have hUA' : Disjoint (edges G (backs G O A {J})) (triangleEdges G U) := by
    rw [backs,edges_union,disjoint_union_left]
    exact ⟨Disjoint.mono_left (edges_mono sdiff_subset) hUa.symm,hUr.symm⟩
  let Q := (P.filter (TwoBlue G O)).erase m.owner
  have hQP : Q ⊆ P.erase m.owner := by
    intro T ht
    obtain ⟨hne,hT⟩ := mem_erase.mp ht
    exact mem_erase.mpr ⟨hne,(mem_filter.mp hT).1⟩
  have hQP' : Q ⊆ P := hQP.trans (erase_subset _ _)
  have hs : {J} ⊆ lightPages G O A P := singleton_subset_iff.mpr t.light_page
  have h' := h.flip_light hs
  have hs' := h.sources_stable (hs.trans light_subset) (h.light_avoids hs)
  have hW := t.switched h (hs.trans light_subset) (mem_singleton_self J)
  refine h'.no_source_pair (h.pack.of_subset hQP')
    (Disjoint.mono_right (edges_mono hQP') h'.avoid) ?_ ?_ t.tri hW.1 hW.2
    (Disjoint.mono_left (edges_mono hQP) (t.disjoint_rest h hmP he).symm)
    (D.face_clique _ _) hUb hUA'
    (Disjoint.mono (edges_mono hQP) (D.face_mem _ _) hD.2.symm) hUW
  · intro T ht
    have hh : T ∈ P.filter (TwoBlue G (turned G O {J})) := by
      rw [hs']; exact erase_subset _ _ ht
    exact (mem_filter.mp hh).2
  · rw [hs']
    exact (card_erase_add_one hm).symm.le

end Tuza

