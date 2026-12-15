import TuzaLean.Exchange

/-!
# Two-page geometry and the first saving in the regional cover

An arbitrary packing of one-blue triangles against a maximum packing gives
a cover of size at most `3*k - a`. No assumptions on the existence of sources,
a fractional cover, or the other slacks are needed. The proof uses the
two-face part of Vuong, arXiv:2612.12882v1, Lemmas 2.1 and 2.3.
-/

noncomputable section

namespace Tuza

open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T U W : Finset V}
  {O A : Finset (Finset V)} {e : Sym2 V} {u v x z : V}

/-- Two faces meet on an edge, not just at a vertex. -/
def Meet (G : SimpleGraph V) (T U : Finset V) : Prop :=
  ¬ Disjoint (triangleEdges G T) (triangleEdges G U)

theorem Meet.symm (h : Meet G T U) : Meet G U T := fun hd => h hd.symm

theorem meet_iff : Meet G T U ↔ ∃ e ∈ triangleEdges G T, e ∈ triangleEdges G U :=
  Finset.not_disjoint_iff

theorem mem_pair_edges :
    s(u,v) ∈ triangleEdges G T ↔ G.Adj u v ∧ u ∈ T ∧ v ∈ T := by
  rw [mem_triangleEdges, G.mem_edgeSet]
  simp [Supports, Sym2.mem_iff, forall_eq_or_imp]

theorem clique_pair_mem (h : G.IsNClique 3 T) (hu : u ∈ T) (hv : v ∈ T) (hn : u ≠ v) :
    s(u,v) ∈ triangleEdges G T :=
  mem_pair_edges.mpr ⟨h.isClique hu hv hn, hu, hv⟩

theorem apex_of_edge (hT : G.IsNClique 3 T) (he : s(u,v) ∈ triangleEdges G T) :
    ∃ x, x ≠ u ∧ x ≠ v ∧ T = {u,v,x} := by
  obtain ⟨hadj, hu,hv⟩ := mem_pair_edges.mp he
  have hs : ({u,v} : Finset V) ⊆ T := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
  have hc : (T \ {u,v}).card = 1 := by
    rw [Finset.card_sdiff hs, hT.card_eq, Finset.card_pair hadj.ne]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc
  have hm : x ∈ T \ {u,v} := by rw [hx]; exact Finset.mem_singleton_self _
  have hn := (Finset.mem_sdiff.mp hm).2
  simp at hn
  refine ⟨x,hn.1,hn.2,?_⟩
  have heq := Finset.sdiff_union_of_subset hs
  rw [hx] at heq
  rw [← heq]
  ext w
  simp; tauto

theorem apex_mem_of_meet (h : Meet G {u,v,x} T) (hno : s(u,v) ∉ triangleEdges G T) :
    x ∈ T := by
  obtain ⟨e,he,hf⟩ := meet_iff.mp h
  by_contra hn
  revert he hf
  refine Sym2.inductionOn e (fun a b he hf => ?_)
  obtain ⟨hadj,ha,hb⟩ := mem_pair_edges.mp he
  obtain ⟨_,ha',hb'⟩ := mem_pair_edges.mp hf
  have hne := hadj.ne
  have heq : s(a,b) = s(u,v) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | contradiction | exact hn ha' | exact hn hb' | simp [Sym2.eq_iff]
  exact hno (heq ▸ hf)

/-- A common spine or the edge between the apices hits every triangle
meeting both pages. The edge between the apices is only required when
a triangle misses the spine; its existence then follows from that triangle. -/
theorem two_pages (hne : x ≠ z) (hW : G.IsNClique 3 W)
    (hx : Meet G {u,v,x} W) (hz : Meet G {u,v,z} W) :
    s(u,v) ∈ triangleEdges G W ∨ s(x,z) ∈ triangleEdges G W := by
  by_cases h : s(u,v) ∈ triangleEdges G W
  · exact Or.inl h
  exact Or.inr (clique_pair_mem hW (apex_mem_of_meet hx h) (apex_mem_of_meet hz h) hne)

theorem pair_cover (hT : G.IsNClique 3 T) (hU : G.IsNClique 3 U)
    (hne : T ≠ U) (h : Meet G T U) :
    ∃ C : Finset (Sym2 V), C.card ≤ 2 ∧ (∀ e ∈ C, e ∈ G.edgeSet) ∧
      ∀ W, G.IsNClique 3 W → Meet G T W → Meet G U W →
        ∃ e ∈ C, Supports W e := by
  obtain ⟨e,he,hf⟩ := meet_iff.mp h
  revert he hf
  refine Sym2.inductionOn e (fun u v he hf => ?_)
  obtain ⟨x,_,_,rfl⟩ := apex_of_edge hT he
  obtain ⟨z,_,_,rfl⟩ := apex_of_edge hU hf
  have hxz : x ≠ z := by rintro rfl; contradiction
  let C := ({s(u,v),s(x,z)} : Finset (Sym2 V)).filter (· ∈ G.edgeSet)
  refine ⟨C, (Finset.card_filter_le _ _).trans Finset.card_le_two,
    fun _ h => (Finset.mem_filter.mp h).2, ?_⟩
  intro W hW hw hw'
  rcases two_pages hxz hW hw hw' with h | h
  · exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, (mem_triangleEdges.mp h).1⟩,
      (mem_triangleEdges.mp h).2⟩
  · exact ⟨_, Finset.mem_filter.mpr ⟨by simp, (mem_triangleEdges.mp h).1⟩,
      (mem_triangleEdges.mp h).2⟩

/-- An outer page has exactly one edge among the roots' edges. -/
def OneBlue (G : SimpleGraph V) (O : Finset (Finset V)) (T : Finset V) : Prop :=
  ((triangleEdges G T) ∩ edges G O).card = 1

theorem OneBlue.unique (hpage : OneBlue G O T) (hO : Packing G O)
    (hu : U ∈ O) (hw : W ∈ O) (h₁ : Meet G U T) (h₂ : Meet G W T) : U = W := by
  obtain ⟨e,he,hf⟩ := meet_iff.mp h₁
  obtain ⟨f,hg,hh⟩ := meet_iff.mp h₂
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hpage
  have he' : e ∈ triangleEdges G T ∩ edges G O :=
    Finset.mem_inter.mpr ⟨hf, mem_edges.mpr ⟨U,hu,he⟩⟩
  have hf' : f ∈ triangleEdges G T ∩ edges G O :=
    Finset.mem_inter.mpr ⟨hh, mem_edges.mpr ⟨W,hw,hg⟩⟩
  rw [ha, Finset.mem_singleton] at he' hf'
  subst e; subst f
  by_contra hne
  exact Finset.disjoint_left.mp (hO.edges_disjoint hu hw hne) he hg

theorem OneBlue.ne_root (hpage : OneBlue G O T) (hO : Packing G O) : T ∉ O := by
  intro ht
  obtain ⟨u,v,x,huv,hux,hvx,hT⟩ := SimpleGraph.is3Clique_iff.mp (hO.1 T ht)
  have h₁ : s(u,v) ∈ triangleEdges G T := mem_pair_edges.mpr ⟨huv,by simp [hT]⟩
  have h₂ : s(u,x) ∈ triangleEdges G T := mem_pair_edges.mpr ⟨hux,by simp [hT]⟩
  have hsub : ({s(u,v),s(u,x)} : Finset (Sym2 V)) ⊆ triangleEdges G T ∩ edges G O := by
    have ha := Finset.mem_inter.mpr (show s(u,v) ∈ triangleEdges G T ∧ s(u,v) ∈ edges G O from
      ⟨h₁, mem_edges.mpr ⟨T,ht,h₁⟩⟩)
    have hb := Finset.mem_inter.mpr (show s(u,x) ∈ triangleEdges G T ∧ s(u,x) ∈ edges G O from
      ⟨h₂, mem_edges.mpr ⟨T,ht,h₂⟩⟩)
    exact Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hne : s(u,v) ≠ s(u,x) := by simp [Sym2.eq_iff, hvx.ne, huv.ne.symm]
  have hc := Finset.card_le_card hsub
  unfold OneBlue at hpage
  rw [Finset.card_pair hne, hpage] at hc
  omega

/-- All sides in the root and its adjacent outer pages. -/
def pageDomain (G : SimpleGraph V) (A : Finset (Finset V)) (R : Finset V) : Finset (Sym2 V) :=
  triangleEdges G R ∪ edges G (touched G A {R})

theorem pageDomains_disjoint (hO : Packing G O) (hA : Packing G A)
    (hblue : ∀ T ∈ A, OneBlue G O T)
    (hu : U ∈ O) (hw : W ∈ O) (hne : U ≠ W) :
    Disjoint (pageDomain G A U) (pageDomain G A W) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  rcases Finset.mem_union.mp he with he|he <;> rcases Finset.mem_union.mp hf with hf|hf
  · exact Finset.disjoint_left.mp (hO.edges_disjoint hu hw hne) he hf
  · obtain ⟨T,ht,hf⟩ := mem_edges.mp hf
    rw [mem_touched,edges_singleton] at ht
    exact hne ((hblue T ht.1).unique hO hu hw (meet_iff.mpr ⟨e,he,hf⟩) (Meet.symm ht.2))
  · obtain ⟨T,ht,he⟩ := mem_edges.mp he
    rw [mem_touched,edges_singleton] at ht
    exact hne ((hblue T ht.1).unique hO hu hw (Meet.symm ht.2) (meet_iff.mpr ⟨e,hf,he⟩))
  obtain ⟨T,ht,he⟩ := mem_edges.mp he
  obtain ⟨S,hs,hf⟩ := mem_edges.mp hf
  rw [mem_touched,edges_singleton] at ht hs
  by_cases hts : T = S
  · subst S
    exact hne ((hblue T ht.1).unique hO hu hw (Meet.symm ht.2) (Meet.symm hs.2))
  exact Finset.disjoint_left.mp (hA.edges_disjoint ht.1 hs.1 hts) he hf

/-- Opening every outer pair saves at least one edge per page.
Only the root packing must be optimal. The further saving at touched
positions in Vuong's Lemma 2.3 is not asserted here. -/
theorem cover_with_pages {k tau : ℕ} (hk : PackingNumber G k) (htau : CoverNumber G tau)
    (hO : Packing G O) (hcard : O.card = k) (hA : Packing G A)
    (hblue : ∀ T ∈ A, OneBlue G O T) : tau + A.card ≤ 3 * k := by
  let paired := touched G O A
  have hp : A.card ≤ paired.card := hO.hall (fun P h => hcard ▸ hk.2 P h) hA
  have hlocal (R : Finset V) (hr : R ∈ O) :
      ∃ C : Finset (Sym2 V), C.card + (if R ∈ paired then 1 else 0) ≤ 3 ∧
        (∀ e ∈ C, e ∈ G.edgeSet) ∧
        ∀ W, G.IsNClique 3 W →
          (∀ P, Packing G P → P.card = 1 → edges G P ⊆ pageDomain G A R →
            ¬ Disjoint (edges G P) (triangleEdges G W)) → ∃ e ∈ C, Supports W e := by
    have hR := hO.1 R hr
    have hsub : edges G {R} ⊆ pageDomain G A R := by
      rw [edges_singleton]; exact Finset.subset_union_left
    by_cases h : R ∈ paired
    · obtain ⟨e,he,hf⟩ := Finset.not_disjoint_iff.mp (mem_touched.mp h).2
      obtain ⟨T,ht,hf⟩ := mem_edges.mp hf
      have hmeet : Meet G R T := meet_iff.mpr ⟨e,he,hf⟩
      obtain ⟨C,hc,hg,hcover⟩ := pair_cover hR (hA.1 T ht)
        (by rintro rfl; exact (hblue _ ht).ne_root hO hr) hmeet
      refine ⟨C,by rw [if_pos h]; omega,hg,?_⟩
      intro W hW hanchor
      refine hcover W hW ?_ ?_
      · simpa only [Meet,edges_singleton] using hanchor _ (Packing.single hR) (by simp) hsub
      have ht' : T ∈ touched G A {R} := by
        rw [mem_touched, edges_singleton]; exact ⟨ht,hmeet.symm⟩
      have hsub' : edges G {T} ⊆ pageDomain G A R :=
        (edges_mono (Finset.singleton_subset_iff.mpr ht')).trans Finset.subset_union_right
      simpa only [Meet,edges_singleton] using hanchor _ (Packing.single (hA.1 _ ht)) (by simp) hsub'
    · refine ⟨triangleEdges G R, by simpa [h] using triangleEdges_card_le_three hR,
        fun _ he => (mem_triangleEdges.mp he).1,?_⟩
      intro W _ hanchor
      obtain ⟨e,he,hf⟩ := Finset.not_disjoint_iff.mp
        (hanchor _ (Packing.single hR) (by simp) hsub)
      exact ⟨e,by simpa only [edges_singleton] using he,(mem_triangleEdges.mp hf).2⟩
  choose! C hc hg hhit using hlocal
  have hcover : Cover G (O.biUnion C) := by
    constructor
    · intro e he
      obtain ⟨R, hr, he⟩ := Finset.mem_biUnion.mp he
      exact hg R hr e he
    intro W hW
    obtain ⟨R,hr,hanchor⟩ := anchored (S := O) (D := pageDomain G A) (d := fun _ => 1)
      hk (fun _ hR _ hS hne => pageDomains_disjoint hO hA hblue hR hS hne)
      (by simp [hcard]) hW
    obtain ⟨e,he,hs⟩ := hhit R hr W hW hanchor
    exact ⟨e,Finset.mem_biUnion.mpr ⟨R,hr,he⟩,hs⟩
  have hs : (∑ R ∈ O, if R ∈ paired then 1 else 0 : ℕ) = paired.card := by
    rw [← Finset.sum_filter]
    have heq : O.filter (· ∈ paired) = paired := by
      ext R
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨touched_subset h, h⟩⟩
    rw [heq]; simp
  have hcost := Finset.sum_le_sum hc
  rw [Finset.sum_add_distrib, hs, Finset.sum_const, smul_eq_mul, hcard] at hcost
  have hle := (htau.2 _ hcover).trans Finset.card_biUnion_le
  omega

#print axioms two_pages
#print axioms pair_cover
#print axioms cover_with_pages

end Tuza
