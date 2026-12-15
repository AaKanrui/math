import TuzaLean.PageContacts

/-! One-gate and two-gate contact incompatibility, in the concrete
configuration of arXiv:2612.12882v1, Lemma 4.3(iii). -/
noncomputable section
namespace Tuza
open scoped Classical BigOperators
variable {V : Type*} {G : SimpleGraph V} {O A P D I : Finset (Finset V)}
  {J : Finset V}

/-- A replacement of k chosen old sources by more than k disjoint one-red
triangles, avoiding the retained sources and A, is impossible. -/
theorem Optimal.source_exchange_bound (h : Optimal G O A P)
    (hD : D ⊆ P.filter (TwoBlue G O))
    (hI : Packing G I) (hB : ∀ T ∈ I, TwoBlue G O T)
    (ha : Disjoint (edges G A) (edges G I))
    (hr : Disjoint (edges G (P.filter (TwoBlue G O) \ D)) (edges G I)) :
    I.card ≤ D.card := by
  have hQ : Packing G (P.filter (TwoBlue G O) \ D) :=
    h.pack.of_subset (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hqa : Disjoint (edges G A) (edges G (P.filter (TwoBlue G O) \ D)) :=
    h.avoid.mono_right (edges_mono (Finset.sdiff_subset.trans (Finset.filter_subset _ _)))
  have hQA : Disjoint (edges G A) (edges G ((P.filter (TwoBlue G O) \ D) ∪ I)) := by
    rw [edges_union,Finset.disjoint_union_right]
    exact ⟨hqa,ha⟩
  have hb : ∀ T ∈ (P.filter (TwoBlue G O) \ D) ∪ I, TwoBlue G O T :=
    fun T he => (Finset.mem_union.mp he).elim
      (fun ht => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2) (hB T)
  have hc := h.bound_sources h.outer rfl (hQ.union hI hr) hQA hb
  rw [Finset.card_union_of_disjoint (hQ.disjoint_of_edges hr),Finset.card_sdiff hD] at hc
  have hsmall := Finset.card_le_card hD
  omega

/-- Clique with red ab and both other edges blue, proved directly from the
three unordered edges (not via an assumed type classification). -/
theorem twoBlue_of_red_identified {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c)
    (hr : s(a,b) ∉ edges G O) (h₁ : s(a,c) ∈ edges G O) (h₂ : s(b,c) ∈ edges G O) :
    TwoBlue G O {a,b,c} := by
  have he : triangleEdges G {a,b,c} ∩ edges G O = {s(a,c),s(b,c)} := by
    rw [edges_of_three hab hac hbc]
    ext e
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl|hl,he⟩
      · exact (hr he).elim
      · exact hl
    · rintro (rfl|rfl)
      · exact ⟨Or.inr (Or.inl rfl),h₁⟩
      · exact ⟨Or.inr (Or.inr rfl),h₂⟩
  unfold TwoBlue
  rw [he,Finset.card_pair]
  simp [Sym2.eq_iff,hab.ne,hac.ne]


/-- A private contact on az with hinge zx, and a two-gate contact on az,ay
cannot coexist: the three explicit faces azy,bzx,acx would replace abz,acy.
The prerequisites are the local configuration furnished by the one-gate
and two-gate contact classification. -/
theorem Optimal.no_mixed_contact {a b z x y c : V}
    (h : Optimal G O A P)
    (hq : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O))
    (hr : ({a,c,y} : Finset V) ∈ P.filter (TwoBlue G O))
    (hqB : s(a,b) ∈ redPart G O {a,b,z})
    (hP1 : FreePage G O A P {a,b,z} {a,b,x})
    (hP2 : FreePage G O A P {a,c,y} {a,c,x})
    (hW : G.IsNClique 3 {a,z,y}) (hWb : TwoBlue G O {a,z,y})
    (hWa : Disjoint (edges G A) (triangleEdges G {a,z,y}))
    (hWr : Disjoint (edges G (P.filter (TwoBlue G O) \ {{a,b,z},{a,c,y}}))
      (triangleEdges G {a,z,y}))
    (hzx : G.Adj z x) (hzxRed : s(z,x) ∉ edges G O) (hzxA : s(z,x) ∉ edges G A)
    (hzxFree : s(z,x) ∉ edges G (P.filter (TwoBlue G O)))
    (hby : b ≠ y) (hcz : c ≠ z) (hbc : b ≠ c) (hxy : x ≠ y) : False := by
  obtain ⟨hqP,hqTwo⟩ := Finset.mem_filter.mp hq
  obtain ⟨hrP,_⟩ := Finset.mem_filter.mp hr
  obtain ⟨hab,haz,hbz⟩ := SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hqP)
  obtain ⟨_,hax,hbx⟩ := SimpleGraph.is3Clique_triple_iff.mp hP1.1
  obtain ⟨hac,_,hcx⟩ := SimpleGraph.is3Clique_triple_iff.mp hP2.1
  obtain ⟨_,hay,hzy⟩ := SimpleGraph.is3Clique_triple_iff.mp hW
  obtain ⟨_,_,hcy⟩ := SimpleGraph.is3Clique_triple_iff.mp (h.pack.1 _ hrP)
  let S := P.filter (TwoBlue G O) \ {{a,b,z},{a,c,y}}
  let B := ({b,z,x} : Finset V)
  let W := ({a,z,y} : Finset V)
  let C := ({a,c,x} : Finset V)
  let D := ({{a,b,z},{a,c,y}} : Finset (Finset V))
  have hD : D ⊆ P.filter (TwoBlue G O) := by simp [D,Finset.insert_subset_iff,hq,hr]
  have hSB : G.IsNClique 3 B := SimpleGraph.is3Clique_triple_iff.mpr ⟨hbz,hbx,hzx⟩
  have hbe : triangleEdges G B = {s(b,z),s(b,x),s(z,x)} := edges_of_three hbz hbx hzx
  have hwe : triangleEdges G W = {s(a,z),s(a,y),s(z,y)} := edges_of_three haz hay hzy
  have hce : triangleEdges G C = {s(a,c),s(a,x),s(c,x)} := edges_of_three hac hax hcx
  have hBzQ : s(b,z) ∈ triangleEdges G {a,b,z} := mem_pair_edges.mpr ⟨hbz,by simp,by simp⟩
  have hBxP : s(b,x) ∈ triangleEdges G {a,b,x} := mem_pair_edges.mpr ⟨hbx,by simp,by simp⟩
  have hBzN : s(b,z) ≠ s(a,b) := by simp [Sym2.eq_iff,haz.ne.symm,hab.ne.symm]
  have hBxN : s(b,x) ≠ s(a,b) := by simp [Sym2.eq_iff,hax.ne.symm,hab.ne.symm]
  have hBzBlue := OneRed.side_blue (h.pack.1 _ hqP) hqTwo hqB hBzQ hBzN
  have hBxBlue := hP1.side_is_blue hqB hBxP hBxN
  have hBt : TwoBlue G O B := by
    have hsub := twoBlue_of_red_identified hzx hbz.symm hbx.symm hzxRed
      (by rwa [Sym2.eq_swap]) (by rwa [Sym2.eq_swap])
    convert hsub using 1
    ext
    simp [B,or_comm,or_left_comm,or_assoc]
  have hsP : S ⊆ P := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have hbxa : s(b,x) ∉ edges G A := fun he => Finset.disjoint_left.mp hP1.2.1 he hBxP
  have hbza : s(b,z) ∉ edges G A := fun he => Finset.disjoint_left.mp h.avoid he
    (mem_edges.mpr ⟨_,hqP,hBzQ⟩)
  have hbar : Disjoint (edges G A) (triangleEdges G B) := by
    rw [hbe]
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at he'
    rcases he' with rfl|rfl|rfl
    · exact hbza he
    · exact hbxa he
    · exact hzxA he
  have hBxP' := hP1.side_avoids_edge hqB hBxP hBxN
  have hBzS : s(b,z) ∉ edges G S := by
    intro he
    obtain ⟨T,hT,ht⟩ := mem_edges.mp he
    have hneq : ({a,b,z} : Finset V) ≠ T := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hT).2 (by simp)
    exact Finset.disjoint_left.mp (h.pack.edges_disjoint hqP (hsP hT) hneq) hBzQ ht
  have hBs : Disjoint (edges G S) (triangleEdges G B) := by
    rw [hbe]
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    simp only [Finset.mem_insert,Finset.mem_singleton] at he'
    rcases he' with rfl|rfl|rfl
    · exact hBzS he
    · exact hBxP' (edges_mono hsP he)
    · exact hzxFree (edges_mono Finset.sdiff_subset he)
  have hCs : Disjoint (edges G S) (triangleEdges G C) := by
    have hh := hP2.avoids_remaining h.pack hrP (show ({a,c,y} : Finset V) ∈ D by simp [D])
    exact hh.mono_left (edges_mono (by
      intro T hT
      exact Finset.mem_sdiff.mpr ⟨hsP hT,(Finset.mem_sdiff.mp hT).2⟩))
  have hBW : Disjoint (triangleEdges G B) (triangleEdges G W) := by
    rw [hbe,hwe]
    refine Finset.disjoint_left.mpr fun e h₁ h₂ => ?_
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl|rfl|rfl <;>
      simp [Sym2.eq_iff, hab.ne, haz.ne, hax.ne, hay.ne, hac.ne, hbz.ne, hbx.ne, hby, hbc, hzx.ne, hzy.ne, hcz, hxy, hcx.ne, hcy.ne, hab.ne.symm, haz.ne.symm, hax.ne.symm, hay.ne.symm, hac.ne.symm, hbz.ne.symm, hbx.ne.symm, hby.symm, hbc.symm, hzx.ne.symm, hzy.ne.symm, hcz.symm, hxy.symm, hcx.ne.symm, hcy.ne.symm] at h₂
  have hBC : Disjoint (triangleEdges G B) (triangleEdges G C) := by
    rw [hbe,hce]
    refine Finset.disjoint_left.mpr fun e h₁ h₂ => ?_
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl|rfl|rfl <;>
      simp [Sym2.eq_iff, hab.ne, haz.ne, hax.ne, hay.ne, hac.ne, hbz.ne, hbx.ne, hby, hbc, hzx.ne, hzy.ne, hcz, hxy, hcx.ne, hcy.ne, hab.ne.symm, haz.ne.symm, hax.ne.symm, hay.ne.symm, hac.ne.symm, hbz.ne.symm, hbx.ne.symm, hby.symm, hbc.symm, hzx.ne.symm, hzy.ne.symm, hcz.symm, hxy.symm, hcx.ne.symm, hcy.ne.symm] at h₂
  have hWC : Disjoint (triangleEdges G W) (triangleEdges G C) := by
    rw [hwe,hce]
    refine Finset.disjoint_left.mpr fun e h₁ h₂ => ?_
    simp only [Finset.mem_insert,Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl|rfl|rfl <;>
      simp [Sym2.eq_iff, hab.ne, haz.ne, hax.ne, hay.ne, hac.ne, hbz.ne, hbx.ne, hby, hbc, hzx.ne, hzy.ne, hcz, hxy, hcx.ne, hcy.ne, hab.ne.symm, haz.ne.symm, hax.ne.symm, hay.ne.symm, hac.ne.symm, hbz.ne.symm, hbx.ne.symm, hby.symm, hbc.symm, hzx.ne.symm, hzy.ne.symm, hcz.symm, hxy.symm, hcx.ne.symm, hcy.ne.symm] at h₂
  let I := ({B} : Finset (Finset V)) ∪ {W} ∪ {C}
  have hBWs : Disjoint (edges G {B}) (edges G {W}) := by simpa using hBW
  have hPu := (Packing.single hSB).union (Packing.single hW) hBWs
  have hPuC : Disjoint (edges G (({B} : Finset (Finset V)) ∪ {W})) (edges G {C}) := by
    simpa [edges_union,Finset.disjoint_union_left] using And.intro hBC hWC
  have hI := hPu.union (Packing.single hP2.1) hPuC
  have hcard : I.card = 3 := by
    unfold I
    rw [Finset.card_union_of_disjoint (hPu.disjoint_of_edges hPuC),
      Finset.card_union_of_disjoint ((Packing.single hSB).disjoint_of_edges hBWs)]
    simp
  have hIB : ∀ T ∈ I, TwoBlue G O T := by
    intro T hT
    simp only [I,Finset.mem_union,Finset.mem_singleton] at hT
    rcases hT with (rfl|rfl)|rfl
    · exact hBt
    · exact hWb
    · exact hP2.2.2.1
  have hIA : Disjoint (edges G A) (edges G I) := by
    simpa [I,edges_union,Finset.disjoint_union_right] using And.intro hbar (And.intro hWa hP2.2.1)
  have hIS : Disjoint (edges G S) (edges G I) := by
    simpa [I,edges_union,Finset.disjoint_union_right] using And.intro hBs (And.intro hWr hCs)
  have hc := h.source_exchange_bound hD hI hIB hIA hIS
  have hd : D.card ≤ 2 := by
    unfold D
    exact (Finset.card_insert_le _ _).trans (by simp)
  change I.card ≤ D.card at hc
  omega

#print axioms Optimal.no_mixed_contact

#print axioms Optimal.source_exchange_bound
end Tuza

