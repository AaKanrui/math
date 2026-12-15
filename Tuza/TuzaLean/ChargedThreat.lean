import TuzaLean.BoundaryUnique
import TuzaLean.Classification

/-!
# A charged source cannot also occur in a residual threat

If the two outer gates differ, a simultaneous flip makes both triangles
admissible. With the same gate they instead complete a tetrahedron: the
fourth face and a free page give the improvement without any flip.
-/

noncomputable section
namespace Tuza.Boundary
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {O A P : Finset (Finset V)} {J W q F L Y : Finset V} {g e t a f d : Sym2 V}

/-- The third edge of a triangle specified by two incident edges. -/
theorem third_edge {x u v : V} (hw : G.IsNClique 3 W)
    (hs : triangleEdges G W = {s(x,u),s(x,v),t}) (hne : u ≠ v) :
    G.Adj u v ∧ t = s(u,v) := by
  obtain ⟨hu,_,hu'⟩ := mem_pair_edges.mp (show s(x,u) ∈ triangleEdges G W by simp [hs])
  obtain ⟨hv,_,hv'⟩ := mem_pair_edges.mp (show s(x,v) ∈ triangleEdges G W by simp [hs])
  have ht := clique_pair_mem hw hu' hv' hne
  refine ⟨(mem_pair_edges.mp ht).1,?_⟩
  rw [hs,mem_insert,mem_insert,mem_singleton] at ht
  have h₁ : s(u,v) ≠ s(x,u) := by simp [Sym2.eq_iff,hu.ne.symm,hv.ne.symm]
  have h₂ : s(u,v) ≠ s(x,v) := by simp [Sym2.eq_iff,hu.ne.symm,hv.ne.symm]
  exact ((ht.resolve_left h₁).resolve_left h₂).symm

/-- The non-common three edges of the three triangles close up. -/
theorem fourth_face (hq : G.IsNClique 3 q) (he : e ∈ triangleEdges G q)
    (hd : d ∈ triangleEdges G q) (hne : e ≠ d) (hg : g ∉ triangleEdges G q)
    (hw : G.IsNClique 3 W) (hs : triangleEdges G W = {g,e,t})
    (hy : G.IsNClique 3 Y) (hs' : triangleEdges G Y = {g,f,d}) :
    ∃ i U, i ∈ triangleEdges G q ∧ i ≠ d ∧ G.IsNClique 3 U ∧
      triangleEdges G U = {t,f,i} := by
  obtain ⟨x,hxe,hxd⟩ := share_vertex hq he hd
  obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp hxe
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp hxd
  have huv : u ≠ v := by rintro rfl; exact hne rfl
  have hxg : x ∈ g := by
    obtain ⟨b,hb,hb'⟩ := share_vertex hw (show g ∈ triangleEdges G W by simp [hs])
      (show s(x,u) ∈ triangleEdges G W by simp [hs])
    obtain ⟨c,hc,hc'⟩ := share_vertex hy (show g ∈ triangleEdges G Y by simp [hs'])
      (show s(x,v) ∈ triangleEdges G Y by simp [hs'])
    by_contra hn
    have hbu : b = u := (Sym2.mem_iff.mp hb').resolve_left (fun eq => hn (eq ▸ hb))
    have hcv : c = v := (Sym2.mem_iff.mp hc').resolve_left (fun eq => hn (eq ▸ hc))
    subst b c
    apply hg
    rw [(Sym2.mem_and_mem_iff huv).mp ⟨hb,hc⟩]
    exact clique_pair_mem hq (mem_pair_edges.mp he).2.2 (mem_pair_edges.mp hd).2.2 huv
  obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hxg
  have hzu : z ≠ u := by rintro rfl; exact hg he
  have hzv : z ≠ v := by rintro rfl; exact hg hd
  obtain ⟨hzU,rfl⟩ := third_edge hw hs hzu
  rw [show ({f,s(x,v)} : Finset (Sym2 V)) = {s(x,v),f} by ext; simp [or_comm]] at hs'
  obtain ⟨hzV,rfl⟩ := third_edge hy hs' hzv
  have hi := clique_pair_mem hq (mem_pair_edges.mp he).2.2 (mem_pair_edges.mp hd).2.2 huv
  have hUV := (mem_pair_edges.mp hi).1
  have hxu := (mem_pair_edges.mp he).1.ne
  have hxv := (mem_pair_edges.mp hd).1.ne
  exact ⟨s(u,v),{z,u,v},hi,by simp [Sym2.eq_iff,hxu.symm,hxv.symm],
    SimpleGraph.is3Clique_iff.mpr ⟨z,u,v,hzU,hzV,hUV,rfl⟩,edges_of_three hzU hzV hUV⟩

theorem two_of_shape {i : Sym2 V} (hs : triangleEdges G W = {t,f,i})
    (ht : t ∉ edges G O) (hf : f ∈ edges G O) (hi : i ∈ edges G O) (hn : f ≠ i) :
    TwoBlue G O W := by
  have heq : triangleEdges G W ∩ edges G O = {f,i} := by
    ext u
    rw [hs,mem_inter]
    simp only [mem_insert,mem_singleton]
    constructor
    · rintro ⟨rfl|h|h,hu⟩
      · contradiction
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl|rfl)
      · exact ⟨Or.inr (Or.inl rfl),hf⟩
      · exact ⟨Or.inr (Or.inr rfl),hi⟩
  unfold TwoBlue
  rw [heq,card_pair hn]

theorem Tagged.equal_gate (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (hd : d ∈ triangleEdges G q) (y : Threat G O A P L Y g f d) : False := by
  have hq := h.pack.1 _ w.owner
  have hg : g ∉ triangleEdges G q := fun hg =>
    disjoint_left.mp h.avoid w.toRaw.outerGate (mem_edges.mpr ⟨q,w.owner,hg⟩)
  obtain ⟨i,U,hi,hid,hu,hs⟩ := fourth_face hq w.tag hd
    (fun eq => y.red (eq ▸ w.toRaw.tagBlue)) hg w.tri w.shape y.tri y.shape
  have hiP := mem_edges.mpr ⟨q,w.owner,hi⟩
  have hiO : i ∈ edges G O := by
    by_contra hn
    exact hid (card_le_one.mp (redPart_single hq w.two).le _ (mem_sdiff.mpr ⟨hi,hn⟩) _
      (mem_sdiff.mpr ⟨hd,y.red⟩))
  have h2 := two_of_shape hs w.extO y.blue hiO (fun he => y.free (he.symm ▸ hiP))
  have hA : Disjoint (edges G A) (triangleEdges G U) := by
    refine disjoint_right.mpr ?_
    intro j hj
    rw [hs,mem_insert,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact w.extA
    · exact free_avoids_pages y.freeRoot
    · exact disjoint_right.mp h.avoid hiP
  have hP : Disjoint (edges G (P.erase q)) (triangleEdges G U) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    have hm := edges_mono (erase_subset _ _) hj
    rw [hs,mem_insert,mem_insert,mem_singleton] at hj'
    rcases hj' with rfl|rfl|rfl
    · exact w.extP hm
    · exact y.free hm
    · obtain ⟨T,ht,he⟩ := mem_edges.mp hj
      exact (mem_erase.mp ht).1 (h.pack.unique_edge (mem_erase.mp ht).2 w.owner he hi)
  obtain ⟨F,hf⟩ := w.hasPage
  have hD : Disjoint (triangleEdges G U) (triangleEdges G F) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    rw [hs,mem_insert,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact w.extP (mem_edges.mpr ⟨q,w.owner,free_red hf hj' w.extO⟩)
    · have hdf : d ∈ redPart G O F := by
        rw [hf.2.2.2.1]
        exact mem_sdiff.mpr ⟨hd,y.red⟩
      have heq := subset_of_two_edges y.tri (show j ≠ d from fun he => y.red (he ▸ y.blue))
        y.free_in y.base_in hj' (mem_sdiff.mp hdf).1
      exact disjoint_left.mp hf.2.1 w.toRaw.outerGate
        (mem_triangleEdges.mpr ⟨(mem_triangleEdges.mp y.gate_in).1,
          fun _ hx => heq (edge_vertex y.gate_in hx)⟩)
    · exact disjoint_left.mp hf.2.2.2.2 (mem_inter.mpr ⟨hj',hiO⟩) hiP
  have hsub := edges_mono (G := G) (sub_erase (q := q) (filter_subset (TwoBlue G O) P))
  exact no_pair h h.outer rfl w.source ((sources h).sub (erase_subset q _))
    hu h2 hA (hP.mono_left hsub)
    hf.1 hf.2.2.1 hf.2.1 ((free_misses h.pack w.owner hf).mono_left hsub) hD

theorem Tagged.distinct_gate (w : Tagged G O A P J W q g e t) (h : Optimal G O A P)
    (hd : d ∈ triangleEdges G q) (y : Threat G O A P L Y a f d) (hn : g ≠ a) : False := by
  have hD : Disjoint (triangleEdges G W) (triangleEdges G Y) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    rw [w.shape,mem_insert,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact hn (y.on_page h hi' w.toRaw.outerGate)
    · exact y.free ((y.on_root hi' w.toRaw.tagBlue) ▸ w.selected)
    · rw [y.shape,mem_insert,mem_insert,mem_singleton] at hi'
      rcases hi' with rfl|rfl|rfl
      · exact w.extA (mem_edges.mpr ⟨L,y.page,y.gate⟩)
      · exact w.extO y.blue
      · exact w.extP y.base
  have hs : {J} ∪ {L} ⊆ A :=
    union_subset (singleton_subset_iff.mpr w.page) (singleton_subset_iff.mpr y.page)
  have ha : Disjoint (edges G (touched G O ({J} ∪ {L}))) (edges G (P.filter (TwoBlue G O))) := by
    rw [touched_union,edges_union,disjoint_union_left]
    exact ⟨w.untouched.2,(h.light_avoids (singleton_subset_iff.mpr y.light_page)).mono_right
      (edges_mono (filter_subset _ _))⟩
  have hW := w.toRaw.switched h.outer hs (mem_union_left _ (mem_singleton_self _))
  have hY := y.switched h hs (mem_union_right _ (mem_singleton_self _))
  have hsub := edges_mono (G := G) (sub_erase (q := q) (filter_subset (TwoBlue G O) P))
  exact no_pair h (h.outer.flip hs) (h.outer.flip_card hs).2 w.source
    (((sources h).flip hs ha).sub (erase_subset q _))
    w.tri hW.1 hW.2 ((w.misses_rest h).mono_left hsub)
    y.tri hY.1 hY.2 ((y.disjoint_rest h w.owner hd).symm.mono_left hsub) hD

theorem no_threat (h : Optimal G O A P) (hq : q ∈ charged G O A P)
    (he : e ∈ triangleEdges G q) (t : Threat G O A P J W g f e) : False := by
  obtain ⟨L,Y,a,b,d,w⟩ := (mem_filter.mp hq).2
  by_cases hn : a = g
  · subst a
    exact w.toTagged.equal_gate h he t
  exact w.toTagged.distinct_gate h he t hn

#print axioms no_threat
end Tuza.Boundary
