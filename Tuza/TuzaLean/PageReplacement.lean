import TuzaLean.FreePages

/-! Occupancy and lexicographic augmentation after free-page replacement,
arXiv:2612.12882v1, Lemma 4.1. -/
noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {O A P D : Finset (Finset V)}
  {Q T W : Finset V} {e : Sym2 V}

theorem FreePage.meet_only_base (hf : FreePage G O A P Q W)
    (hq : Q ∈ P) : triangleEdges G W ∩ edges G (A ∪ P) = redPart G O Q := by
  ext e
  constructor
  · intro he
    obtain ⟨hw,hk⟩ := Finset.mem_inter.mp he
    rw [edges_union] at hk
    have hp := (Finset.mem_union.mp hk).resolve_left
      (fun ha => Finset.disjoint_left.mp hf.2.1 ha hw)
    have hnb : e ∉ edges G O := fun heO =>
      Finset.disjoint_left.mp hf.2.2.2.2 (Finset.mem_inter.mpr ⟨hw,heO⟩) hp
    rw [←hf.2.2.2.1]
    exact Finset.mem_sdiff.mpr ⟨hw,hnb⟩
  · intro he
    have hw : e ∈ redPart G O W := hf.2.2.2.1 ▸ he
    exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw).1,
      mem_edges.mpr ⟨Q,Finset.mem_union_right _ hq,(Finset.mem_sdiff.mp he).1⟩⟩

theorem FreePage.avoids_remaining (hf : FreePage G O A P Q W)
    (hp : Packing G P) (hQ : Q ∈ P) (hD : Q ∈ D) :
    Disjoint (edges G (P \ D)) (triangleEdges G W) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hw
  obtain ⟨T,hT,ht⟩ := mem_edges.mp he
  obtain ⟨htP,htD⟩ := Finset.mem_sdiff.mp hT
  have hn : T ≠ Q := fun h => htD (h.symm ▸ hD)
  have heK := mem_edges.mpr ⟨T,Finset.mem_union_right A htP,ht⟩
  have hred : e ∈ redPart G O Q := by
    rw [←hf.meet_only_base hQ]
    exact Finset.mem_inter.mpr ⟨hw,heK⟩
  exact Finset.disjoint_left.mp (hp.edges_disjoint htP hQ hn) ht
    (Finset.mem_sdiff.mp hred).1

/-- Page choices on distinct sources are edge-disjoint as soon as their blue
sides are edge-disjoint. Their red bases already belong to the source packing. -/
theorem FreePage.disjoint_of_sides {R U : Finset V}
    (hW : FreePage G O A P Q W) (hU : FreePage G O A P R U)
    (hp : Packing G P) (hq : Q ∈ P) (hr : R ∈ P) (hn : Q ≠ R)
    (hs : Disjoint (bluePart G O W) (bluePart G O U)) :
    Disjoint (triangleEdges G W) (triangleEdges G U) := by
  refine Finset.disjoint_left.mpr ?_
  intro e heW heU
  by_cases heB : e ∈ edges G O
  · exact Finset.disjoint_left.mp hs (Finset.mem_inter.mpr ⟨heW,heB⟩)
      (Finset.mem_inter.mpr ⟨heU,heB⟩)
  · have heQ : e ∈ redPart G O Q := hW.2.2.2.1 ▸ Finset.mem_sdiff.mpr ⟨heW,heB⟩
    have heR : e ∈ redPart G O R := hU.2.2.2.1 ▸ Finset.mem_sdiff.mpr ⟨heU,heB⟩
    exact Finset.disjoint_left.mp (hp.edges_disjoint hq hr hn)
      (Finset.mem_sdiff.mp heQ).1 (Finset.mem_sdiff.mp heR).1

/-- Exchanging an edge-disjoint choice of free pages for their sources
preserves the entire optimality profile, not only p and m. -/
theorem Optimal.replace_pages
    (h : Optimal G O A P) (hD : D ⊆ P.filter (TwoBlue G O))
    (f : Finset V → Finset V)
    (hf : ∀ Q ∈ D, FreePage G O A P Q (f Q))
    (hd : ∀ Q ∈ D, ∀ R ∈ D, Q ≠ R →
      Disjoint (triangleEdges G (f Q)) (triangleEdges G (f R))) :
    Optimal G O A ((P \ D) ∪ D.image f) := by
  have hDP := hD.trans (Finset.filter_subset _ _)
  have hinj : Set.InjOn f D := by
    intro Q hQ R hR heq
    by_contra hn
    have hh := hd Q hQ R hR hn
    rw [heq] at hh
    obtain ⟨e,he⟩ := triangleEdges_nonempty ((hf R hR).1)
    exact (Finset.disjoint_left.mp hh he he)
  have hI : Packing G (D.image f) := by
    constructor
    · intro W hW
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hW
      exact (hf Q hQ).1
    · intro W hW U hU hne e he hw hu
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hU
      have hneq : Q ≠ R := fun h => hne (congrArg f h)
      exact (Finset.disjoint_left.mp (hd Q hQ R hR hneq))
        (mem_triangleEdges.mpr ⟨he,hw⟩) (mem_triangleEdges.mpr ⟨he,hu⟩)
  have hRest := h.pack.of_subset (Finset.sdiff_subset (s := P) (t := D))
  have hdis : Disjoint (edges G (P \ D)) (edges G (D.image f)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hE
    obtain ⟨W,hW,hew⟩ := mem_edges.mp hE
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hW
    exact Finset.disjoint_left.mp ((hf Q hQ).avoids_remaining h.pack (hDP hQ) hQ) he hew
  have havI : Disjoint (edges G A) (edges G (D.image f)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf'
    obtain ⟨W,hW,hew⟩ := mem_edges.mp hf'
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hW
    exact Finset.disjoint_left.mp (hf Q hQ).2.1 he hew
  have hiCard := Finset.card_image_of_injOn hinj
  have hiBlue : (D.image f).filter (TwoBlue G O) = D.image f :=
    Finset.filter_eq_self.mpr (fun T hT => by
      obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hT
      exact (hf Q hQ).2.2.1)
  have hRestBlue : (P \ D).filter (TwoBlue G O) = P.filter (TwoBlue G O) \ D := by
    ext
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hfin := hRest.disjoint_of_edges hdis
  have hle₁ := Finset.card_le_card hD
  have hle₂ := Finset.card_le_card hDP
  apply h.rebuild h.outer rfl (hRest.union hI hdis)
  · rw [edges_union, Finset.disjoint_union_right]
    exact ⟨Disjoint.mono_right (edges_mono Finset.sdiff_subset) h.avoid,havI⟩
  · rw [Finset.filter_union, Finset.card_union_of_disjoint
      ((hfin.mono_left (Finset.filter_subset _ _)).mono_right (Finset.filter_subset _ _)),
        hRestBlue, hiBlue, Finset.card_sdiff hD, hiCard]
    omega
  · rw [Finset.card_union_of_disjoint hfin, Finset.card_sdiff hDP, hiCard]
    omega

/-- Lemma 4.1(b), phrased as an obstruction for a lexicographically optimal
packing: no packing of disjoint free-page replacements of the touched
sources can leave room for the additional triangle. -/
theorem Optimal.no_extra_after_replacements
    (h : Optimal G O A P) (hD : D ⊆ P.filter (TwoBlue G O))
    (f : Finset V → Finset V)
    (hf : ∀ Q ∈ D, FreePage G O A P Q (f Q))
    (hd : ∀ Q ∈ D, ∀ R ∈ D, Q ≠ R →
      Disjoint (triangleEdges G (f Q)) (triangleEdges G (f R)))
    (hw : G.IsNClique 3 W) (ha : Disjoint (triangleEdges G W) (edges G A))
    (hp : Disjoint (triangleEdges G W) (edges G (P \ D)))
    (hi : ∀ Q ∈ D, Disjoint (triangleEdges G W) (triangleEdges G (f Q))) : False := by
  have hh := h.replace_pages hD f hf hd
  apply hh.hits_triangle hw
  rw [edges_union,Finset.disjoint_union_right,edges_union,Finset.disjoint_union_right]
  refine ⟨ha,hp,?_⟩
  refine Finset.disjoint_left.mpr fun e he he' => ?_
  obtain ⟨T,hT,ht⟩ := mem_edges.mp he'
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hT
  exact Finset.disjoint_left.mp (hi Q hQ) he ht


/-- Lemma 4.1(a). A one-red check triangle may be blocked by an all-blue
packing member; only the old one-red triangles need to leave room for it. -/
theorem Optimal.no_extra_after_source_replacements
    (h : Optimal G O A P) (hD : D ⊆ P.filter (TwoBlue G O))
    (f : Finset V → Finset V)
    (hf : ∀ Q ∈ D, FreePage G O A P Q (f Q))
    (hd : ∀ Q ∈ D, ∀ R ∈ D, Q ≠ R →
      Disjoint (triangleEdges G (f Q)) (triangleEdges G (f R)))
    (hw : G.IsNClique 3 W) (hb : TwoBlue G O W)
    (ha : Disjoint (triangleEdges G W) (edges G A))
    (hp : Disjoint (triangleEdges G W) (edges G (P.filter (TwoBlue G O) \ D)))
    (hi : ∀ Q ∈ D, Disjoint (triangleEdges G W) (triangleEdges G (f Q))) : False := by
  let P' := (P \ D) ∪ D.image f
  let Q' := P'.filter (TwoBlue G O)
  have h' : Optimal G O A P' := h.replace_pages hD f hf hd
  have hqCard : Q'.card = (P.filter (TwoBlue G O)).card :=
    le_antisymm (h.sourceMax h.outer rfl h'.pack h'.avoid)
      (h'.sourceMax h.outer rfl h.pack h.avoid)
  have hq : Packing G Q' := h'.pack.of_subset (Finset.filter_subset _ _)
  have hqAvoid : Disjoint (edges G A) (edges G Q') :=
    h'.avoid.mono_right (edges_mono (Finset.filter_subset _ _))
  have hQ' : Q' = (P.filter (TwoBlue G O) \ D) ∪ D.image f := by
    ext T
    simp only [Q',P', Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h₁|h₂,hb⟩
      · exact Or.inl ⟨⟨h₁.1,hb⟩,h₁.2⟩
      · exact Or.inr h₂
    · rintro (⟨⟨h₁,hb⟩,hn⟩|hT)
      · exact ⟨Or.inl ⟨h₁,hn⟩,hb⟩
      · obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hT
        exact ⟨Or.inr hT,(hf R hR).2.2.1⟩
  have hdis : Disjoint (edges G Q') (edges G {W}) := by
    rw [hQ',edges_union,edges_singleton,Finset.disjoint_union_left]
    refine ⟨hp.symm,?_⟩
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨T,hT,ht⟩ := mem_edges.mp he
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.disjoint_left.mp (hi Q hQ) he' ht
  have havoid : Disjoint (edges G A) (edges G (Q' ∪ {W})) := by
    rw [edges_union,edges_singleton,Finset.disjoint_union_right]
    exact ⟨hqAvoid,ha.symm⟩
  have hs : ∀ T ∈ Q' ∪ {W}, TwoBlue G O T := by
    rintro T hT
    rcases Finset.mem_union.mp hT with h₁|h₂
    · exact (Finset.mem_filter.mp h₁).2
    · rwa [Finset.mem_singleton.mp h₂]
  have hle := h.bound_sources h.outer rfl (hq.union (Packing.single hw) hdis) havoid hs
  rw [Finset.card_union_of_disjoint (hq.disjoint_of_edges hdis), Finset.card_singleton, hqCard] at hle
  omega


/-- If an actual one-red triangle meets just one source, every one of that
source's free pages must hit it. Else swap the source and add this triangle. -/
theorem Optimal.single_contact_meets_every_page
    (h : Optimal G O A P) (hQ : Q ∈ P.filter (TwoBlue G O))
    (hw : G.IsNClique 3 W) (hb : TwoBlue G O W)
    (ha : Disjoint (triangleEdges G W) (edges G A))
    (hp : Disjoint (triangleEdges G W) (edges G (P.filter (TwoBlue G O) \ {Q})))
    (hf : FreePage G O A P Q T) : Meet G W T := by
  intro hn
  have hs : ({Q} : Finset (Finset V)) ⊆ P.filter (TwoBlue G O) :=
    Finset.singleton_subset_iff.mpr hQ
  refine h.no_extra_after_source_replacements hs (fun _ => T) ?_ ?_ hw hb ha hp ?_
  · intro R hR
    rw [Finset.mem_singleton.mp hR]
    exact hf
  · intro R hR U hU hne
    exact (hne ((Finset.mem_singleton.mp hR).trans (Finset.mem_singleton.mp hU).symm)).elim
  · intro R hR
    exact hn

theorem FreePage.ne_source (hf : FreePage G O A P Q T) (hQ : Q ∈ P) : T ≠ Q := by
  rintro rfl
  have hc := hf.2.2.1
  change (bluePart G O T).card = 2 at hc
  obtain ⟨e,he⟩ := Finset.card_pos.mp (show 0 < (bluePart G O T).card from by omega)
  exact Finset.disjoint_left.mp hf.2.2.2.2 he (mem_edges.mpr
    ⟨T,hQ,(Finset.mem_inter.mp he).1⟩)

/-- The geometric conclusion of Lemma 4.3(i): a check triangle touching just
the indicated source gate determines the source's only possible free page. -/
theorem Optimal.one_gate_page_unique {a b z x : V}
    (h : Optimal G O A P)
    (hQ : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O))
    (hbase : s(a,b) ∈ redPart G O {a,b,z})
    (hw : G.IsNClique 3 {a,z,x}) (hb : TwoBlue G O {a,z,x})
    (ha : Disjoint (triangleEdges G {a,z,x}) (edges G A))
    (hn : s(a,b) ∉ triangleEdges G {a,z,x})
    (hp : Disjoint (triangleEdges G {a,z,x})
      (edges G (P.filter (TwoBlue G O) \ {{a,b,z}})))
    (hf : FreePage G O A P {a,b,z} T) :
    T = {a,b,x} := by
  have hQ' := (Finset.mem_filter.mp hQ).1
  have he : s(a,b) ∈ redPart G O T := hf.2.2.2.1.symm ▸ hbase
  obtain ⟨y,hya,_,rfl⟩ := apex_of_edge hf.1 (Finset.mem_sdiff.mp he).1
  have hyz : y ≠ z := by
    intro hy
    subst y
    exact hf.ne_source hQ' rfl
  have hm := (h.single_contact_meets_every_page hQ hw hb ha hp hf).symm
  have hy := apex_mem_of_meet hm hn
  simp only [Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with hya'|hyz'|rfl
  · exact (hya hya').elim
  · exact (hyz hyz').elim
  · rfl

theorem Optimal.one_gate_single_source {a b z x : V}
    (h : Optimal G O A P)
    (hQ : ({a,b,z} : Finset V) ∈ P.filter (TwoBlue G O))
    (hbase : s(a,b) ∈ redPart G O {a,b,z})
    (hw : G.IsNClique 3 {a,z,x}) (hb : TwoBlue G O {a,z,x})
    (ha : Disjoint (triangleEdges G {a,z,x}) (edges G A))
    (hn : s(a,b) ∉ triangleEdges G {a,z,x})
    (hp : Disjoint (triangleEdges G {a,z,x})
      (edges G (P.filter (TwoBlue G O) \ {{a,b,z}})))
    (hfree : ∃ T, FreePage G O A P {a,b,z} T) :
    ({a,b,z} : Finset V) ∈ singleSources G O A P := by
  obtain ⟨T,hT⟩ := hfree
  have heq := h.one_gate_page_unique hQ hbase hw hb ha hn hp hT
  exact Finset.mem_filter.mpr ⟨hQ,T,hT,fun U hU =>
    (h.one_gate_page_unique hQ hbase hw hb ha hn hp hU).trans heq.symm⟩

#print axioms Optimal.one_gate_single_source

#print axioms Optimal.no_extra_after_source_replacements
#print axioms FreePage.meet_only_base
#print axioms Optimal.replace_pages
#print axioms Optimal.no_extra_after_replacements
end Tuza

