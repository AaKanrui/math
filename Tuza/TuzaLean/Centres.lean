import TuzaLean.Grouping

/-!
# Choosing the centres of the nontrivial regions

One representative per touched position is enough. Its opposite, unpaired
root is forced to be distinct from all the other representatives' unpaired
roots; the same remains true after adjoining double contacts.
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T R U W : Finset V}
  {O A B C P Q S : Finset (Finset V)} {e : Sym2 V} {k : ℕ}

theorem Packing.avoids_member (hd : Disjoint (edges G A) (edges G Q)) (ht : T ∈ Q) :
    Disjoint (edges G A) (triangleEdges G T) := by
  simpa only [edges_singleton] using
    (Disjoint.mono_right (edges_mono (Finset.singleton_subset_iff.mpr ht)) hd)

theorem Packing.disjoint_of_nonmeeting (hn : ∀ T ∈ P, ∀ U ∈ Q, ¬ Meet G T U) :
    Disjoint (edges G P) (edges G Q) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨T,ht,hT⟩ := mem_edges.mp he
  obtain ⟨U,hu,hU⟩ := mem_edges.mp hf
  exact hn T ht U hu (meet_iff.mpr ⟨e,hT,hU⟩)

theorem Packing.nonmeeting (hd : Disjoint (edges G P) (edges G Q)) (ht : T ∈ P) (hu : U ∈ Q) :
    ¬ Meet G T U := by
  intro hm
  obtain ⟨e,he,hf⟩ := meet_iff.mp hm
  exact Finset.disjoint_left.mp hd (mem_edges.mpr ⟨_,ht,he⟩) (mem_edges.mpr ⟨_,hu,hf⟩)

/-- The data needed for the four- and six-face centres before completing
them by singleton roots. The parameter `m` caps the multiplicity on
paired roots: one for Vuong's estimate and two for the stronger estimate. -/
structure Centres (G : SimpleGraph V) (O A C : Finset (Finset V)) (m : ℕ) : Prop where
  pack : Packing G C
  disj : Disjoint (edges G A) (edges G C)
  depth : ∀ T ∈ C, (touched G O {T} \ touched G O A).card = 1
  degree : ∀ T ∈ C, 1 ≤ (touched G O {T} ∩ touched G O A).card ∧
    (touched G O {T} ∩ touched G O A).card ≤ m
  separate : ∀ R ∈ touched G O A, ∀ T ∈ C, ∀ U ∈ C, Meet G R T → Meet G R U → T = U

/-- Pick one link for each touched paired position; the original packing
of one-red triangles may have several such links at a position. -/
theorem Outer.choose_links (h : Outer G O A) (hQ : Packing G Q)
    (hd : Disjoint (edges G A) (edges G Q)) (hblue : ∀ T ∈ Q, TwoBlue G O T) :
    ∃ C ⊆ Q, Centres G O A C 1 ∧ C.card = (touched G (touched G O A) Q).card := by
  let X := touched G (touched G O A) Q
  have hex (R : Finset V) (hr : R ∈ X) : ∃ T ∈ Q, Meet G R T := (mem_touched_iff.mp hr).2
  choose! f hf hm using hex
  have hpos (R : Finset V) (hr : R ∈ X) :
      (touched G O {f R} ∩ touched G O A) = {R} ∧
      (touched G O {f R} \ touched G O A).card = 1 :=
    (h.link_card (hQ.1 _ (hf R hr)) (hblue _ (hf R hr))
      (Packing.avoids_member hd (hf R hr)) (touched_subset hr) (hm _ hr)).2
  have hinj : Set.InjOn f (↑X : Set (Finset V)) := by
    intro R hr W hw he
    have hp := (hpos R hr).1
    rw [he,(hpos W hw).1, Finset.singleton_inj] at hp
    exact hp.symm
  have hsub : X.image f ⊆ Q := by
    intro T ht
    obtain ⟨R,hr,rfl⟩ := Finset.mem_image.mp ht
    exact hf _ hr
  refine ⟨X.image f,hsub,⟨hQ.of_subset hsub,Disjoint.mono_right (edges_mono hsub) hd,
    ?_,?_,?_⟩,Finset.card_image_of_injOn hinj⟩
  · intro T ht
    obtain ⟨R,hr,rfl⟩ := Finset.mem_image.mp ht
    exact (hpos _ hr).2
  · intro T ht
    obtain ⟨R,hr,rfl⟩ := Finset.mem_image.mp ht
    rw [(hpos _ hr).1]; simp
  intro R hr T ht U hu hT hU
  obtain ⟨R₁,hr₁,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨R₂,hr₂,rfl⟩ := Finset.mem_image.mp hu
  have hp (W : Finset V) (hw : W ∈ X) (hw' : Meet G R (f W)) : R = W := by
    have he : R ∈ touched G O {f W} ∩ touched G O A :=
      Finset.mem_inter.mpr ⟨mem_touch_single.mpr ⟨touched_subset hr,hw'⟩,hr⟩
    rwa [(hpos W hw).1, Finset.mem_singleton] at he
  rw [← hp _ hr₁ hT,← hp _ hr₂ hU]

theorem Outer.add_doubles (h : Outer G O A) (hc : Centres G O A C 1) (hS : Packing G S)
    (hd : Disjoint (edges G A) (edges G S)) (hcs : Disjoint (edges G C) (edges G S))
    (hcard : ∀ T ∈ S, (touched G O {T} ∩ touched G O A).card = 2)
    (hnew : ∀ R ∈ touched G O A, ∀ T ∈ C, ∀ U ∈ S, Meet G R T → ¬ Meet G R U)
    (hsep : ∀ R ∈ touched G O A, ∀ T ∈ S, ∀ U ∈ S, Meet G R T → Meet G R U → T = U) :
    Centres G O A (C ∪ S) 2 := by
  refine ⟨hc.pack.union hS hcs, ?_, ?_, ?_, ?_⟩
  · rw [edges_union]
    exact Finset.disjoint_union_right.mpr ⟨hc.disj,hd⟩
  · intro T ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact hc.depth T ht
    exact (h.double_card (hS.1 T ht) (Packing.avoids_member hd ht) (hcard _ ht)).2
  · intro T ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨hl,hh⟩ := hc.degree T ht
      omega
    rw [hcard T ht]; omega
  intro R hr T ht U hu hm hn
  rcases Finset.mem_union.mp ht with ht|ht <;> rcases Finset.mem_union.mp hu with hu|hu
  · exact hc.separate R hr T ht U hu hm hn
  · exact False.elim (hnew R hr T ht U hu hm hn)
  · exact False.elim (hnew R hr U hu T ht hn hm)
  exact hsep R hr T ht U hu hm hn

variable {m : ℕ}

theorem Centres.unique (hc : Centres G O A C m) (h : Outer G O A)
    (hr : R ∈ O) (ht : T ∈ C) (hu : U ∈ C) (hm : Meet G R T) (hn : Meet G R U) : T = U := by
  by_cases hp : R ∈ touched G O A
  · exact hc.separate _ hp _ ht _ hu hm hn
  exact h.unpaired_unique hc.pack hc.disj ht hu (hc.depth _ ht) (hc.depth _ hu) hr hp hm hn

theorem Centres.not_root (hc : Centres G O A C m) (h : Outer G O A)
    (ht : T ∈ C) : T ∉ O := by
  intro ho
  have hsum := Finset.card_sdiff_add_card_inter (touched G O {T}) (touched G O A)
  have hp := (hc.degree _ ht).1
  rw [hc.depth _ ht, touched_single_in h.roots ho,Finset.card_singleton] at hsum
  rw [touched_single_in h.roots ho] at hp
  omega

/-- Centres and the roots left unassigned by them, one index per region. -/
def leaders (G : SimpleGraph V) (O C : Finset (Finset V)) : Finset (Finset V) :=
  C ∪ (O \ touched G O C)

theorem leaders_root (ht : T ∈ leaders G O C) (hn : T ∉ C) : T ∈ O ∧ T ∉ touched G O C :=
  Finset.mem_sdiff.mp ((Finset.mem_union.mp ht).resolve_left hn)

theorem Centres.leaders_pack (hc : Centres G O A C m) (h : Outer G O A) :
    Packing G (leaders G O C) := by
  refine hc.pack.union (h.roots.of_subset (Finset.sdiff_subset)) (Packing.disjoint_of_nonmeeting ?_)
  intro T ht U hu hm
  obtain ⟨ho,hn⟩ := Finset.mem_sdiff.mp hu
  exact hn (mem_touched_iff.mpr ⟨ho,T,ht,hm.symm⟩)

/-- The root sets within regions partition O. -/
theorem Centres.partition (hc : Centres G O A C m) (h : Outer G O A) :
    ((↑(leaders G O C) : Set (Finset V)).PairwiseDisjoint (fun T => touched G O {T})) ∧
    (leaders G O C).biUnion (fun T => touched G O {T}) = O := by
  constructor
  · refine Finset.pairwiseDisjoint_iff.mpr ?_
    intro T ht U hu hboth
    obtain ⟨R,hr⟩ := hboth
    obtain ⟨hr₁,hr₂⟩ := Finset.mem_inter.mp hr
    obtain ⟨ho,hm⟩ := mem_touch_single.mp hr₁
    have hn := (mem_touch_single.mp hr₂).2
    by_cases ht' : T ∈ C
    · by_cases hu' : U ∈ C
      · exact hc.unique h ho ht' hu' hm hn
      obtain ⟨hU,hno⟩ := leaders_root hu hu'
      rw [touched_single_in h.roots hU, Finset.mem_singleton] at hr₂
      subst U
      exact False.elim (hno (mem_touched_iff.mpr ⟨ho,T,ht',hm⟩))
    obtain ⟨hT,hno⟩ := leaders_root ht ht'
    rw [touched_single_in h.roots hT, Finset.mem_singleton] at hr₁
    subst T
    by_cases hu' : U ∈ C
    · exact False.elim (hno (mem_touched_iff.mpr ⟨ho,U,hu',hn⟩))
    rwa [touched_single_in h.roots (leaders_root hu hu').1, Finset.mem_singleton] at hr₂
  ext R
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨T,_,hr⟩
    exact touched_subset hr
  intro hr
  by_cases hp : R ∈ touched G O C
  · obtain ⟨T,ht,hm⟩ := (mem_touched_iff.mp hp).2
    exact ⟨T,Finset.mem_union.mpr (Or.inl ht),mem_touch_single.mpr ⟨hr,hm⟩⟩
  exact ⟨R,Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hr,hp⟩)),
    by rw [touched_single_in h.roots hr]; simp⟩

#print axioms Outer.choose_links
#print axioms Outer.add_doubles
#print axioms Centres.partition

end Tuza
