import TuzaLean.PageReplacement
import TuzaLean.PrivateFaces

/-! Local free-page collision patterns in Vuong, arXiv:2612.12882v1, Lemma 4.2. -/
noncomputable section
namespace Tuza
open scoped Classical BigOperators
variable {V : Type*} {G : SimpleGraph V}
  {O A P : Finset (Finset V)} {J : Finset V}

/-- Classification of equality among the blue sides of two pages, at two
distinct oriented gates of a check triangle. The hypotheses say the near
endpoints are on the triangle, the far endpoints and apices are off it, the
sources have distinct far endpoints, and their occupied edges are not free.
The two residual patterns are common tail and common head. -/
theorem page_blue_collision {a b z c d w x y : V}
    (ha : a ∈ J) (hc : c ∈ J)
    (hb : b ∉ J) (hd : d ∉ J) (hx : x ∉ J) (hy : y ∉ J)
    (hbd : b ≠ d) (hgate : a = c ∨ a = w ∨ z = c ∨ z = w)
    (hnot₁ : s(a,x) ≠ s(c,d)) (hnot₂ : s(a,x) ≠ s(w,d))
    (hnot₃ : s(c,y) ≠ s(z,b))
    (hcol : s(a,x) = s(c,y) ∨ s(a,x) = s(d,y) ∨
      s(b,x) = s(c,y) ∨ s(b,x) = s(d,y)) :
    (a = c ∧ x = y) ∨ (z = w ∧ x = d ∧ y = b) := by
  have hxc : x ≠ c := fun h => hx (h.symm ▸ hc)
  have hya : y ≠ a := fun h => hy (h.symm ▸ ha)
  have had : a ≠ d := fun h => hd (h ▸ ha)
  have hbc : b ≠ c := fun h => hb (h.symm ▸ hc)
  simp only [Sym2.eq_iff] at hcol
  rcases hcol with h₁|h₂|h₃|h₄
  · exact Or.inl (h₁.resolve_right (fun h => hya h.1.symm))
  · exact ((h₂.resolve_right (fun h => hya h.1.symm)).1 |> had).elim
  · exact ((h₃.resolve_right (fun h => hxc h.2)).1 |> hbc).elim
  · obtain ⟨hby,hxd⟩ := h₄.resolve_left (fun h => hbd h.1)
    refine Or.inr ⟨?_,hxd,hby.symm⟩
    rcases hgate with hac|haw|hzc|hzw
    · exact (hnot₁ (Sym2.eq_iff.mpr (Or.inl ⟨hac,hxd⟩))).elim
    · exact (hnot₂ (Sym2.eq_iff.mpr (Or.inl ⟨haw,hxd⟩))).elim
    · exact (hnot₃ (Sym2.eq_iff.mpr (Or.inl ⟨hzc.symm,hby.symm⟩))).elim
    · exact hzw

/-- If the common-head pattern would complete a residual triangle with
two red edges and one blue, maximality of the outer family excludes it. -/
theorem Optimal.no_residual_one_blue {a b c : V} (h : Optimal G O A P)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hA : Disjoint (edges G A) (triangleEdges G {a,b,c}))
    (hr₁ : s(a,b) ∉ edges G O) (hr₂ : s(a,c) ∉ edges G O)
    (hblue : s(b,c) ∈ edges G O) : False := by
  have hcl : G.IsNClique 3 {a,b,c} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
  have hs : triangleEdges G {a,b,c} ∩ edges G O = {s(b,c)} := by
    rw [edges_of_three hab hac hbc]
    ext e
    constructor
    · intro he
      obtain ⟨he,hO⟩ := Finset.mem_inter.mp he
      rcases Finset.mem_insert.mp he with rfl|he
      · exact (hr₁ hO).elim
      · rcases Finset.mem_insert.mp he with rfl|he
        · exact (hr₂ hO).elim
        · exact he
    · rintro he
      rw [Finset.mem_singleton.mp he]
      exact Finset.mem_inter.mpr ⟨by simp,hblue⟩
  rcases h.residual hcl hA with h₂|h₃
  · unfold TwoBlue at h₂
    rw [hs,Finset.card_singleton] at h₂
    omega
  · unfold ThreeBlue at h₃
    rw [hs,Finset.card_singleton] at h₃
    omega

/-- The common-head collision is impossible if the remaining check-triangle
edge is red. This formulation only needs the three actual local edges;
the caller supplies each edge's membership in the residual graph. -/
theorem Optimal.no_common_head_red_chord {a b c : V} (h : Optimal G O A P)
    (h₁ : s(a,b) ∈ G.edgeSet) (h₂ : s(a,c) ∈ G.edgeSet)
    (h₃ : s(b,c) ∈ G.edgeSet)
    (ha₁ : s(a,b) ∉ edges G A) (ha₂ : s(a,c) ∉ edges G A)
    (ha₃ : s(b,c) ∉ edges G A)
    (hr₁ : s(a,b) ∉ edges G O) (hr₂ : s(a,c) ∉ edges G O)
    (hblue : s(b,c) ∈ edges G O) : False := by
  have hab := G.mem_edgeSet.mp h₁
  have hac := G.mem_edgeSet.mp h₂
  have hbc := G.mem_edgeSet.mp h₃
  refine h.no_residual_one_blue hab hac hbc ?_ hr₁ hr₂ hblue
  rw [edges_of_three hab hac hbc]
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  rcases Finset.mem_insert.mp he' with rfl|he'
  · exact ha₁ he
  · rcases Finset.mem_insert.mp he' with rfl|he'
    · exact ha₂ he
    · rw [Finset.mem_singleton.mp he'] at he
      exact ha₃ he


/-- Each side of a free page avoids every original source edge. -/
theorem FreePage.side_avoids_edge
    {a b x : V} {Q : Finset V} {e : Sym2 V}
    (hf : FreePage G O A P Q {a,b,x})
    (hbase : s(a,b) ∈ redPart G O Q)
    (he : e ∈ triangleEdges G {a,b,x}) (hn : e ≠ s(a,b)) :
    e ∉ edges G P := by
  have hab : s(a,b) ∈ redPart G O {a,b,x} := hf.2.2.2.1.symm ▸ hbase
  have hr : redPart G O {a,b,x} = {s(a,b)} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hab)
      (by rw [redPart_single hf.1 hf.2.2.1, Finset.card_singleton])).symm
  have hblue : e ∈ edges G O := by
    by_contra hnB
    have hr' : e ∈ redPart G O {a,b,x} := Finset.mem_sdiff.mpr ⟨he,hnB⟩
    rw [hr] at hr'
    exact hn (Finset.mem_singleton.mp hr')
  exact Finset.disjoint_left.mp hf.2.2.2.2 (Finset.mem_inter.mpr ⟨he,hblue⟩)

theorem FreePage.side_is_blue
    {a b x : V} {Q : Finset V} {e : Sym2 V}
    (hf : FreePage G O A P Q {a,b,x})
    (hbase : s(a,b) ∈ redPart G O Q)
    (he : e ∈ triangleEdges G {a,b,x}) (hn : e ≠ s(a,b)) :
    e ∈ edges G O := by
  have hab : s(a,b) ∈ redPart G O {a,b,x} := hf.2.2.2.1.symm ▸ hbase
  have hr : redPart G O {a,b,x} = {s(a,b)} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hab)
      (by rw [redPart_single hf.1 hf.2.2.1, Finset.card_singleton])).symm
  by_contra hnB
  have hr' : e ∈ redPart G O {a,b,x} := Finset.mem_sdiff.mpr ⟨he,hnB⟩
  rw [hr] at hr'
  exact hn (Finset.mem_singleton.mp hr')

/-- If both blue edges of a one-red check triangle are already occupied,
and it avoids every selected base, no free page can meet it. -/
theorem FreePage.avoids_check_triangle
    {Q W : Finset V}
    (hf : FreePage G O A P Q W)
    (hR : Disjoint (redPart G O Q) (triangleEdges G J))
    (hB : bluePart G O J ⊆ edges G P) :
    Disjoint (triangleEdges G W) (triangleEdges G J) := by
  refine Finset.disjoint_left.mpr fun e heW heJ => ?_
  by_cases heO : e ∈ edges G O
  · exact Finset.disjoint_left.mp hf.2.2.2.2 (Finset.mem_inter.mpr ⟨heW,heO⟩)
      (hB (Finset.mem_inter.mpr ⟨heJ,heO⟩))
  · have hr : e ∈ redPart G O W := Finset.mem_sdiff.mpr ⟨heW, heO⟩
    exact Finset.disjoint_left.mp hR (hf.2.2.2.1 ▸ hr) heJ

/-- A contact on two sources forces *all* pairs of possible replacement
pages to collide. The shape of a collision is handled separately. -/
theorem Optimal.two_gate_pages_meet {Q R X Y : Finset V}
    (h : Optimal G O A P) (hq : Q ∈ P.filter (TwoBlue G O))
    (hr : R ∈ P.filter (TwoBlue G O))
    (hj : G.IsNClique 3 J) (hb : TwoBlue G O J)
    (ha : Disjoint (triangleEdges G J) (edges G A))
    (hp : Disjoint (triangleEdges G J) (edges G (P.filter (TwoBlue G O) \ {Q,R})))
    (hfX : FreePage G O A P Q X) (hfY : FreePage G O A P R Y)
    (hX : Disjoint (triangleEdges G X) (triangleEdges G J))
    (hY : Disjoint (triangleEdges G Y) (triangleEdges G J)) : Meet G X Y := by
  intro hn
  have hD : ({Q,R} : Finset (Finset V)) ⊆ P.filter (TwoBlue G O) := by
    simp [Finset.insert_subset_iff,hq,hr]
  let f := fun T : Finset V => if T = Q then X else Y
  have hf_q : f Q = X := by simp [f]
  have hDu : ∀ S ∈ ({Q,R} : Finset (Finset V)), Q ≠ R → S = Q ∨ S = R := by
    simp
  by_cases hqR : Q = R
  · subst R
    have hh : Disjoint (triangleEdges G J) (edges G (P.filter (TwoBlue G O) \ {Q})) := by
      simpa using hp
    exact h.single_contact_meets_every_page hq hj hb ha hh hfX hX.symm
  have hf_r : f R = Y := by simp [f,Ne.symm hqR]
  refine h.no_extra_after_source_replacements hD f ?_ ?_ hj hb ha hp ?_
  · intro S hS
    rcases hDu S hS hqR with rfl|rfl
    · rwa [hf_q]
    · rwa [hf_r]
  · intro S hS T hT hneq
    rcases hDu S hS hqR with rfl|rfl <;> rcases hDu T hT hqR with rfl|rfl
    · exact (hneq rfl).elim
    · rwa [hf_q,hf_r]
    · rw [hf_q,hf_r]
      exact hn.symm
    · exact (hneq rfl).elim
  · intro S hS
    rcases hDu S hS hqR with rfl|rfl
    · rw [hf_q]
      exact hX.symm
    · rw [hf_r]
      exact hY.symm


theorem FreePage.bluePart_eq_sides {Q : Finset V} {a b x : V}
    (hf : FreePage G O A P Q {a,b,x}) (hbase : s(a,b) ∈ redPart G O Q) :
    bluePart G O {a,b,x} = {s(a,x),s(b,x)} := by
  obtain ⟨hab,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp hf.1
  have hnx : s(a,x) ≠ s(a,b) := by simp [Sym2.eq_iff,hbx.ne.symm,hab.ne]
  have hny : s(b,x) ≠ s(a,b) := by simp [Sym2.eq_iff,hab.ne.symm,hbx.ne.symm,hax.ne.symm]
  have hex := hf.side_is_blue hbase
    (mem_pair_edges.mpr ⟨hax,by simp,by simp⟩) hnx
  have hey := hf.side_is_blue hbase
    (mem_pair_edges.mpr ⟨hbx,by simp,by simp⟩) hny
  have hnot := (Finset.mem_sdiff.mp hbase).2
  unfold bluePart
  rw [edges_of_three hab hax hbx]
  ext e
  constructor
  · intro h
    obtain ⟨hm,ho⟩ := Finset.mem_inter.mp h
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact (hnot ho).elim
    · exact hm
  · intro hm
    refine Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hm, ?_⟩
    rcases Finset.mem_insert.mp hm with rfl|he
    · exact hex
    · rw [Finset.mem_singleton.mp he]
      exact hey

theorem two_sources_far_endpoints_ne {a b z c d w : V}
    (hP : Packing G P) (hq : ({a,b,z} : Finset V) ∈ P)
    (hr : ({c,d,w} : Finset V) ∈ P) (hn : ({a,b,z} : Finset V) ≠ {c,d,w})
    (hj : G.IsNClique 3 J) (hgate₁ : s(a,z) ∈ triangleEdges G J)
    (hgate₂ : s(c,w) ∈ triangleEdges G J) (hb : b ∉ J) : b ≠ d := by
  rintro rfl
  obtain ⟨k,hk₁,hk₂⟩ := share_vertex hj hgate₁ hgate₂
  have hkJ := (mem_triangleEdges.mp hgate₁).2 k hk₁
  have hkb : k ≠ b := fun h => hb (h ▸ hkJ)
  have hkv : k ∈ ({a,b,z} : Finset V) := by
    simpa [Sym2.mem_iff,or_comm,or_left_comm,or_assoc] using
      (show k = a ∨ k = z ∨ k = b from Or.imp_right Or.inl (Sym2.mem_iff.mp hk₁))
  have hkc : k ∈ ({c,b,w} : Finset V) := by
    simpa [Sym2.mem_iff,or_comm,or_left_comm,or_assoc] using
      (show k = c ∨ k = w ∨ k = b from Or.imp_right Or.inl (Sym2.mem_iff.mp hk₂))
  exact Finset.disjoint_left.mp (hP.edges_disjoint hq hr hn)
    (clique_pair_mem (hP.1 _ hq) hkv (by simp) hkb)
    (clique_pair_mem (hP.1 _ hr) hkc (by simp) hkb)

/-- Lemma 4.2 for genuine free pages of an optimal packing. Off-triangle
apices are stipulated as in Vuong; the blocked edges and distinct far
endpoints are derived rather than assumed. -/
theorem Optimal.free_pages_collision {a b z c d w x y : V}
    (h : Optimal G O A P)
    (hq : ({a,b,z} : Finset V) ∈ P) (hr : ({c,d,w} : Finset V) ∈ P)
    (hn : ({a,b,z} : Finset V) ≠ {c,d,w})
    (hj : G.IsNClique 3 J)
    (hgq : s(a,z) ∈ triangleEdges G J) (hgr : s(c,w) ∈ triangleEdges G J)
    (hqB : s(a,b) ∈ redPart G O {a,b,z})
    (hrB : s(c,d) ∈ redPart G O {c,d,w})
    (hqN : s(a,b) ∉ triangleEdges G J) (hrN : s(c,d) ∉ triangleEdges G J)
    (hx : x ∉ J) (hy : y ∉ J)
    (hfX : FreePage G O A P {a,b,z} {a,b,x})
    (hfY : FreePage G O A P {c,d,w} {c,d,y})
    (hmeet : Meet G {a,b,x} {c,d,y}) :
    (a = c ∧ x = y) ∨ (z = w ∧ x = d ∧ y = b) := by
  obtain ⟨_,ha,hz⟩ := mem_pair_edges.mp hgq
  obtain ⟨_,hc,hw⟩ := mem_pair_edges.mp hgr
  obtain ⟨hab,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp hfX.1
  obtain ⟨hcd,hcy,hdy⟩ := SimpleGraph.is3Clique_triple_iff.mp hfY.1
  have hb : b ∉ J := fun hm => hqN (clique_pair_mem hj ha hm hab.ne)
  have hd : d ∉ J := fun hm => hrN (clique_pair_mem hj hc hm hcd.ne)
  have hbd := two_sources_far_endpoints_ne h.pack hq hr hn hj hgq hgr hb
  obtain ⟨k,hk₁,hk₂⟩ := share_vertex hj hgq hgr
  have hg : a = c ∨ a = w ∨ z = c ∨ z = w := by
    rcases Sym2.mem_iff.mp hk₁ with h|h <;> rcases Sym2.mem_iff.mp hk₂ with h'|h'
    · exact Or.inl (h.symm.trans h')
    · exact Or.inr (Or.inl (h.symm.trans h'))
    · exact Or.inr (Or.inr (Or.inl (h.symm.trans h')))
    · exact Or.inr (Or.inr (Or.inr (h.symm.trans h')))
  have hxa := hfX.side_avoids_edge hqB
    (mem_pair_edges.mpr ⟨hax,by simp,by simp⟩)
    (show s(a,x) ≠ s(a,b) by simp [Sym2.eq_iff,hbx.ne.symm,hab.ne])
  have hyc := hfY.side_avoids_edge hrB
    (mem_pair_edges.mpr ⟨hcy,by simp,by simp⟩)
    (show s(c,y) ≠ s(c,d) by simp [Sym2.eq_iff,hdy.ne.symm,hcd.ne])
  have hdw := (SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hr)).2.2
  have hbz := (SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hq)).2.2
  have hn1 : s(a,x) ≠ s(c,d) := fun he =>
    hxa (he.symm ▸ mem_edges.mpr ⟨_,hr,(Finset.mem_sdiff.mp hrB).1⟩)
  have hn2 : s(a,x) ≠ s(w,d) := fun he =>
    hxa (he.symm ▸ mem_edges.mpr
      ⟨_,hr,mem_pair_edges.mpr ⟨hdw.symm,by simp,by simp⟩⟩)
  have hn3 : s(c,y) ≠ s(z,b) := fun he =>
    hyc (he.symm ▸ mem_edges.mpr
      ⟨_,hq,mem_pair_edges.mpr ⟨hbz.symm,by simp,by simp⟩⟩)
  obtain ⟨e,heX,heY⟩ := meet_iff.mp hmeet
  have heO : e ∈ edges G O := by
    by_contra hRed
    have hXred : e ∈ redPart G O {a,b,x} := Finset.mem_sdiff.mpr ⟨heX,hRed⟩
    have hYred : e ∈ redPart G O {c,d,y} := Finset.mem_sdiff.mpr ⟨heY,hRed⟩
    rw [hfX.2.2.2.1] at hXred
    rw [hfY.2.2.2.1] at hYred
    exact Finset.disjoint_left.mp (h.pack.edges_disjoint hq hr hn)
      (Finset.mem_sdiff.mp hXred).1 (Finset.mem_sdiff.mp hYred).1
  have hexb : e ∈ bluePart G O {a,b,x} := Finset.mem_inter.mpr ⟨heX,heO⟩
  have heyb : e ∈ bluePart G O {c,d,y} := Finset.mem_inter.mpr ⟨heY,heO⟩
  rw [hfX.bluePart_eq_sides hqB] at hexb
  rw [hfY.bluePart_eq_sides hrB] at heyb
  have hcol : s(a,x) = s(c,y) ∨ s(a,x) = s(d,y) ∨
      s(b,x) = s(c,y) ∨ s(b,x) = s(d,y) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hexb heyb
    rcases hexb with hx|hx <;> rcases heyb with hy|hy
    · exact Or.inl (hx.symm.trans hy)
    · exact Or.inr (Or.inl (hx.symm.trans hy))
    · exact Or.inr (Or.inr (Or.inl (hx.symm.trans hy)))
    · exact Or.inr (Or.inr (Or.inr (hx.symm.trans hy)))
  exact page_blue_collision ha hc hb hd hx hy hbd hg hn1 hn2 hn3 hcol


theorem OneRed.side_blue {T : Finset V} {e f : Sym2 V} (ht : G.IsNClique 3 T)
    (hb : TwoBlue G O T) (hred : e ∈ redPart G O T)
    (hf : f ∈ triangleEdges G T) (hne : f ≠ e) : f ∈ edges G O := by
  have hr : redPart G O T = {e} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hred)
      (by rw [redPart_single ht hb, Finset.card_singleton])).symm
  by_contra hn
  have hf' : f ∈ redPart G O T := Finset.mem_sdiff.mpr ⟨hf,hn⟩
  rw [hr] at hf'
  exact hne (Finset.mem_singleton.mp hf')

/-- Every free page on the first source and every free page on the second
has the same apex, and the two contact gates have a common tail. This is
the main part of Lemma 4.3(ii), on an actual optimal packing. -/
theorem Optimal.two_gate_common_tail {a b z c d w x y : V}
    (h : Optimal G O A P)
    (hq : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O))
    (hr : ({c,d,w} : Finset V) ∈ P.filter (TwoBlue G O))
    (hne : ({a,b,z} : Finset V) ≠ {c,d,w})
    (hj : G.IsNClique 3 J) (hb : TwoBlue G O J)
    (ha : Disjoint (triangleEdges G J) (edges G A))
    (hgq : s(a,z) ∈ triangleEdges G J) (hgr : s(c,w) ∈ triangleEdges G J)
    (hqB : s(a,b) ∈ redPart G O {a,b,z})
    (hrB : s(c,d) ∈ redPart G O {c,d,w})
    (hqN : s(a,b) ∉ triangleEdges G J) (hrN : s(c,d) ∉ triangleEdges G J)
    (hRest : Disjoint (triangleEdges G J)
      (edges G (P.filter (TwoBlue G O) \ {{a,b,z},{c,d,w}})))
    (hfX : FreePage G O A P {a,b,z} {a,b,x})
    (hfY : FreePage G O A P {c,d,w} {c,d,y}) :
    a = c ∧ x = y := by
  obtain ⟨hqP,hqTwo⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrP,hrTwo⟩ := Finset.mem_filter.mp hr
  obtain ⟨haz,haJ,hzJ⟩ := mem_pair_edges.mp hgq
  obtain ⟨hcw,hcJ,hwJ⟩ := mem_pair_edges.mp hgr
  have hqcl := h.pack.1 _ hqP
  have hrcl := h.pack.1 _ hrP
  have hqGate : s(a,z) ∈ triangleEdges G {a,b,z} :=
    mem_pair_edges.mpr ⟨haz,by simp,by simp⟩
  have hrGate : s(c,w) ∈ triangleEdges G {c,d,w} :=
    mem_pair_edges.mpr ⟨hcw,by simp,by simp⟩
  have hnq : s(a,z) ≠ s(a,b) := by
    obtain ⟨hab,_,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp hqcl
    simp [Sym2.eq_iff,hab.ne,hbz.ne.symm]
  have hnr : s(c,w) ≠ s(c,d) := by
    obtain ⟨hcd,_,hdw⟩ := SimpleGraph.is3Clique_triple_iff.mp hrcl
    simp [Sym2.eq_iff,hcd.ne,hdw.ne.symm]
  have hbgq := OneRed.side_blue hqcl hqTwo hqB hqGate hnq
  have hbgr := OneRed.side_blue hrcl hrTwo hrB hrGate hnr
  have hgate_ne : s(a,z) ≠ s(c,w) := fun heq =>
    Finset.disjoint_left.mp (h.pack.edges_disjoint hqP hrP hne) hqGate (heq ▸ hrGate)
  have hbJ : bluePart G O J = {s(a,z),s(c,w)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [bluePart,Finset.insert_subset_iff,hgq,hgr,hbgq,hbgr]
    · change (bluePart G O J).card = 2 at hb
      rw [hb,Finset.card_pair hgate_ne]
  have hBP : bluePart G O J ⊆ edges G P := by
    rw [hbJ]
    simp [Finset.insert_subset_iff]
    exact ⟨⟨_,hqP,hqGate⟩,⟨_,hrP,hrGate⟩⟩
  have hqr : redPart G O {a,b,z} = {s(a,b)} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hqB)
      (by rw [redPart_single hqcl hqTwo,Finset.card_singleton])).symm
  have hrr : redPart G O {c,d,w} = {s(c,d)} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hrB)
      (by rw [redPart_single hrcl hrTwo,Finset.card_singleton])).symm
  have hX := hfX.avoids_check_triangle (by rw [hqr]; simpa using hqN) hBP
  have hY := hfY.avoids_check_triangle (by rw [hrr]; simpa using hrN) hBP
  obtain ⟨hab,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp hfX.1
  obtain ⟨hcd,hcy,hdy⟩ := SimpleGraph.is3Clique_triple_iff.mp hfY.1
  have hxJ : x ∉ J := fun hx =>
    Finset.disjoint_left.mp hX (mem_pair_edges.mpr ⟨hax,by simp,by simp⟩)
      (clique_pair_mem hj haJ hx hax.ne)
  have hyJ : y ∉ J := fun hy =>
    Finset.disjoint_left.mp hY (mem_pair_edges.mpr ⟨hcy,by simp,by simp⟩)
      (clique_pair_mem hj hcJ hy hcy.ne)
  have hm := h.two_gate_pages_meet hq hr hj hb ha hRest hfX hfY hX hY
  rcases h.free_pages_collision hqP hrP hne hj hgq hgr hqB hrB hqN hrN hxJ hyJ
      hfX hfY hm with htail|⟨rfl,hxd,hyb⟩
  · exact htail
  · exfalso
    subst x
    subst y
    have hac : a ≠ c := fun heq => hgate_ne (congrArg (fun v => s(v,z)) heq)
    have hacE := clique_pair_mem hj haJ hcJ hac
    have hacRed : s(a,c) ∉ edges G O := by
      intro ho
      have h₁ : s(a,c) ∈ bluePart G O J := Finset.mem_inter.mpr ⟨hacE,ho⟩
      rw [hbJ] at h₁
      have hcz := hcw.ne
      have haz := haz.ne
      simp [Sym2.eq_iff,hac,haz,hcz,hcz.symm] at h₁
    have hbcE := mem_pair_edges.mpr
      (show G.Adj b c ∧ b ∈ ({c,d,b} : Finset V) ∧ c ∈ ({c,d,b} : Finset V) from
        ⟨hcy.symm,by simp,by simp⟩)
    have hbcBlue : s(b,c) ∈ edges G O := hfY.side_is_blue hrB hbcE
      (by simp [Sym2.eq_iff,hcy.ne.symm,hdy.ne.symm,hcd.ne.symm])
    refine h.no_common_head_red_chord (mem_triangleEdges.mp (Finset.mem_sdiff.mp hqB).1).1
      (mem_triangleEdges.mp hacE).1 (mem_triangleEdges.mp hbcE).1 ?_ ?_ ?_
      (Finset.mem_sdiff.mp hqB).2 hacRed hbcBlue
    · intro he
      exact Finset.disjoint_left.mp h.avoid he (mem_edges.mpr
        ⟨_,hqP,(Finset.mem_sdiff.mp hqB).1⟩)
    · exact fun he => Finset.disjoint_left.mp ha hacE he
    · exact fun he => Finset.disjoint_left.mp hfY.2.1 he hbcE


theorem Optimal.two_gate_single_sources {a b z c d w : V}
    (h : Optimal G O A P)
    (hq : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O))
    (hr : ({c,d,w} : Finset V) ∈ P.filter (TwoBlue G O))
    (hne : ({a,b,z} : Finset V) ≠ {c,d,w})
    (hj : G.IsNClique 3 J) (hb : TwoBlue G O J)
    (ha : Disjoint (triangleEdges G J) (edges G A))
    (hgq : s(a,z) ∈ triangleEdges G J) (hgr : s(c,w) ∈ triangleEdges G J)
    (hqB : s(a,b) ∈ redPart G O {a,b,z})
    (hrB : s(c,d) ∈ redPart G O {c,d,w})
    (hqN : s(a,b) ∉ triangleEdges G J) (hrN : s(c,d) ∉ triangleEdges G J)
    (hRest : Disjoint (triangleEdges G J)
      (edges G (P.filter (TwoBlue G O) \ {{a,b,z},{c,d,w}})))
    (hpages : ∃ X Y, FreePage G O A P {a,b,z} X ∧ FreePage G O A P {c,d,w} Y) :
    ({a,b,z} : Finset V) ∈ singleSources G O A P ∧
      ({c,d,w} : Finset V) ∈ singleSources G O A P ∧ a = c := by
  obtain ⟨X,Y,hX,hY⟩ := hpages
  have hredX : s(a,b) ∈ redPart G O X := hX.2.2.2.1.symm ▸ hqB
  have hredY : s(c,d) ∈ redPart G O Y := hY.2.2.2.1.symm ▸ hrB
  obtain ⟨x,_,_,rfl⟩ := apex_of_edge hX.1 (Finset.mem_sdiff.mp hredX).1
  obtain ⟨y,_,_,rfl⟩ := apex_of_edge hY.1 (Finset.mem_sdiff.mp hredY).1
  have hxy := h.two_gate_common_tail hq hr hne hj hb ha hgq hgr hqB hrB hqN hrN hRest hX hY
  refine ⟨Finset.mem_filter.mpr ⟨hq,_,hX,?_⟩,
    Finset.mem_filter.mpr ⟨hr,_,hY,?_⟩,hxy.1⟩
  · intro Z hZ
    have hredZ : s(a,b) ∈ redPart G O Z := hZ.2.2.2.1.symm ▸ hqB
    obtain ⟨u,_,_,rfl⟩ := apex_of_edge hZ.1 (Finset.mem_sdiff.mp hredZ).1
    have hu := h.two_gate_common_tail hq hr hne hj hb ha hgq hgr hqB hrB hqN hrN hRest hZ hY
    rw [hu.2.trans hxy.2.symm]
  · intro Z hZ
    have hredZ : s(c,d) ∈ redPart G O Z := hZ.2.2.2.1.symm ▸ hrB
    obtain ⟨u,_,_,rfl⟩ := apex_of_edge hZ.1 (Finset.mem_sdiff.mp hredZ).1
    have hu := h.two_gate_common_tail hq hr hne hj hb ha hgq hgr hqB hrB hqN hrN hRest hX hZ
    rw [hu.2.symm.trans hxy.2]

#print axioms Optimal.two_gate_single_sources

#print axioms Optimal.two_gate_common_tail

#print axioms Optimal.free_pages_collision

#print axioms Optimal.two_gate_pages_meet

#print axioms page_blue_collision
#print axioms Optimal.no_common_head_red_chord
end Tuza

