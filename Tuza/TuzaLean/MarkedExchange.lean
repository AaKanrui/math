import TuzaLean.MarkedGeometry

/-!
# Augmenting a marked packing

We measure progress by adding a packed triangle while losing at most nine
marks. This avoids selecting a lexicographic maximizer.
-/

noncomputable section
namespace Tuza.Marked
open scoped Classical BigOperators

variable {V ι : Type*} {G : SimpleGraph V} {J T W W' : Finset V}
  {R X Q I : Finset (Finset V)} {e : Sym2 V} {F : ι → Mark V}
  {D U : Finset ι} {i j : ι}

def Augmentable (G : SimpleGraph V) (R : Finset (Finset V))
    (F : ι → Mark V) (D : Finset ι) : Prop :=
  ∃ R' D', Family G R' F D' ∧ R'.card = R.card + 1 ∧ D.card ≤ D'.card + 9

def lost (F : ι → Mark V) (D : Finset ι) (X : Finset (Finset V)) : Finset ι :=
  D.filter (fun i => (F i).owner ∈ X)

def carriers (G : SimpleGraph V) (F : ι → Mark V) (U : Finset ι) (e : Sym2 V) : Finset ι :=
  U.filter (fun i => e ∈ (F i).body G)

theorem Family.type_inj (h : Family G R F D) (hu : U ⊆ D) (e : Sym2 V) :
    Set.InjOn (fun i => (F i).tet) (carriers G F U e) := by
  intro i hi j hj he
  obtain ⟨hi,hai⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj,haj⟩ := Finset.mem_filter.mp hj
  by_contra hne
  exact Finset.disjoint_left.mp (h.apart i (hu hi) j (hu hj) hne he) hai haj

theorem Family.two_types (h : Family G R F D) (hu : U ⊆ D) (e : Sym2 V) :
    (carriers G F U e).card ≤ 2 := by
  have hd := Finset.card_le_card_of_injOn (t := Finset.univ)
    (fun i => (F i).tet) (fun _ _ => Finset.mem_univ _) (h.type_inj hu e)
  simpa using hd

theorem Family.one_type (h : Family G R F D) (hu : U ⊆ D)
    (hi : i ∈ D) (ha : e ∈ (F i).body G) (hn : i ∉ U) :
    (carriers G F U e).card ≤ 1 := by
  have diff (j) (hj : j ∈ carriers G F U e) : (F i).tet ≠ (F j).tet := by
    intro heq
    obtain ⟨hj,hb⟩ := Finset.mem_filter.mp hj
    have hne : i ≠ j := by rintro rfl; contradiction
    exact Finset.disjoint_left.mp (h.apart i hi j (hu hj) hne heq) ha hb
  apply Finset.card_le_one.mpr
  intro j hj k hk
  apply h.type_inj hu e hj hk
  have hj' := diff _ hj
  have hk' := diff _ hk
  cases hb : (F i).tet <;> simp [hb] at hj' hk' <;> exact hj'.trans hk'.symm

/-- A lost owner costs all its marks; each new free edge costs at most
two more, or at most one if already carried by a lost mark. -/
theorem Family.augment (h : Family G R F D) (hs : X ⊆ R)
    (hI : Packing G I) (hcard : I.card = X.card + 1)
    (hd : Disjoint (edges G (R \ X)) (edges G I))
    (A B : Finset (Sym2 V)) (hcover : edges G I \ edges G R ⊆ A ∪ B)
    (hA : ∀ e ∈ A, ∃ i ∈ lost F D X, e ∈ (F i).body G)
    (hcost : (lost F D X).card + A.card + 2 * B.card ≤ 9) : Augmentable G R F D := by
  let L := lost F D X
  let S := D \ L
  let K := A.biUnion (carriers G F S)
  let H := B.biUnion (carriers G F S)
  let D' := S \ (K ∪ H)
  have hS : S ⊆ D := Finset.sdiff_subset
  have hK : K.card ≤ A.card * 1 := by
    apply Finset.card_biUnion_le_card_mul
    intro e he
    obtain ⟨i,hi,hai⟩ := hA e he
    exact h.one_type hS (Finset.mem_filter.mp hi).1 hai
      (fun hn => (Finset.mem_sdiff.mp hn).2 hi)
  have hH : H.card ≤ B.card * 2 := Finset.card_biUnion_le_card_mul _ _ _
    (fun e _ => h.two_types hS e)
  have hP := h.pack.of_subset (Finset.sdiff_subset (s := R) (t := X))
  have hD : D' ⊆ D := fun _ hi => hS (Finset.mem_sdiff.mp hi).1
  refine ⟨(R \ X) ∪ I, D', ⟨hP.union hI hd, ?_, ?_, ?_⟩,?_,?_⟩
  · intro i hi
    have v := h.valid _ (hD hi)
    obtain ⟨hiS, hn⟩ := Finset.mem_sdiff.mp hi
    have ho : (F i).owner ∈ R \ X :=
      Finset.mem_sdiff.mpr ⟨v.owned,fun hx =>
        (Finset.mem_sdiff.mp hiS).2 (Finset.mem_filter.mpr ⟨hD hi,hx⟩)⟩
    refine ⟨Finset.mem_union_left _ ho,v.triangle,v.diff,v.hinge,?_⟩
    intro e he ha
    by_cases her : e ∈ edges G R
    · exact v.occupied he her
    rw [edges_union] at ha
    rcases Finset.mem_union.mp ha with ha|ha
    · exact (her (edges_mono Finset.sdiff_subset ha)).elim
    have hc : i ∈ carriers G F S e := Finset.mem_filter.mpr ⟨hiS,he⟩
    rcases Finset.mem_union.mp (hcover (Finset.mem_sdiff.mpr ⟨ha,her⟩)) with he'|he'
    · exact (hn (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e,he',hc⟩))).elim
    · exact (hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he',hc⟩))).elim
  · exact fun i hi j hj => h.apart i (hD hi) j (hD hj)
  · exact fun i hi j hj => h.cross i (hD hi) j (hD hj)
  · rw [Finset.card_union_of_disjoint (hP.disjoint_of_edges hd), Finset.card_sdiff hs, hcard]
    have := Finset.card_le_card hs
    omega
  · have h₁ : D.card ≤ S.card + L.card := Finset.card_le_card_sdiff_add_card
    have h₂ : S.card ≤ D'.card + (K ∪ H).card := Finset.card_le_card_sdiff_add_card
    have h₃ := Finset.card_union_le K H
    change L.card + A.card + 2 * B.card ≤ 9 at hcost
    omega

/-- Supply contracts the compositional part of the exchange to a single
fact for each inserted triangle: it comes from an owner being removed. -/
def Supplied (G : SimpleGraph V) (F : ι → Mark V) (D : Finset ι)
    (X Q : Finset (Finset V)) : Prop :=
  ∀ W ∈ Q, ∃ i ∈ lost F D X, Supply G (F i) W

theorem Family.supplied_avoids (h : Family G R F D) (hq : Supplied G F D X Q) :
    Disjoint (edges G (R \ X)) (edges G Q) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨T,ht,het⟩ := mem_edges.mp he
  obtain ⟨W,hw,hew⟩ := mem_edges.mp hf
  obtain ⟨i,hi,hs⟩ := hq W hw
  obtain ⟨hi,ho⟩ := Finset.mem_filter.mp hi
  obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp ht
  have hne : (F i).owner ≠ T := by rintro rfl; contradiction
  exact Finset.disjoint_left.mp ((h.valid _ hi).avoid h.pack ht hne) (hs.sub hew) het

theorem Supplied.carried (hq : Supplied G F D X Q) (e) (he : e ∈ edges G Q \ edges G R) :
    ∃ i ∈ lost F D X, e ∈ (F i).body G := by
  obtain ⟨W,hw,hew⟩ := mem_edges.mp (Finset.mem_sdiff.mp he).1
  obtain ⟨i,hi,hs⟩ := hq W hw
  exact ⟨i,hi,hs.sub hew⟩

theorem Family.supplied_free (h : Family G R F D) (hq : Supplied G F D X Q) :
    (edges G Q \ edges G R).card ≤ Q.card * 2 := by
  let f := fun W => triangleEdges G W \ edges G R
  have hs : edges G Q \ edges G R ⊆ Q.biUnion f := by
    intro e he
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨W,hw,hew⟩ := mem_edges.mp he
    exact Finset.mem_biUnion.mpr ⟨W,hw,Finset.mem_sdiff.mpr ⟨hew,hn⟩⟩
  apply (Finset.card_le_card hs).trans
  apply Finset.card_biUnion_le_card_mul
  intro W hw
  obtain ⟨i,hi,hs⟩ := hq W hw
  obtain ⟨e,hew,heo⟩ := meet_iff.mp hs.hit
  have he' := mem_edges.mpr ⟨_,(h.valid _ (Finset.mem_filter.mp hi).1).owned,heo⟩
  have hinter : 0 < (triangleEdges G W ∩ edges G R).card :=
    Finset.card_pos.mpr ⟨e,Finset.mem_inter.mpr ⟨hew,he'⟩⟩
  have htotal := Finset.card_sdiff_add_card_inter (triangleEdges G W) (edges G R)
  have h3 := triangleEdges_card_le_three hs.triangle
  unfold f
  omega


theorem Family.lost_single (h : Family G R F D) (ht : T ∈ R) :
    (lost F D {T}).card ≤ 3 := by
  apply le_trans _ (triangleEdges_card_le_three (h.pack.1 T ht))
  apply Finset.card_le_card_of_injOn (fun i => s((F i).a,(F i).b))
  · intro i hi
    obtain ⟨hi,ho⟩ := Finset.mem_filter.mp hi
    rw [← Finset.mem_singleton.mp ho]
    exact (h.valid _ hi).spine.2
  · exact fun _ hi _ hj => h.spine_inj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1

theorem Family.owner_inj (h : Family G R F D) (hn : ¬ Augmentable G R F D) :
    Set.InjOn (fun i => (F i).owner) D := by
  intro i hi j hj ho
  by_contra hne
  obtain ⟨W,W',hW,hW',hd⟩ := h.same_owner hi hj hne ho
  let X := ({(F i).owner} : Finset (Finset V))
  let Q := ({W} ∪ {W'} : Finset (Finset V))
  have hx : X ⊆ R := Finset.singleton_subset_iff.mpr (h.valid i hi).owned
  have hg : Disjoint (edges G {W}) (edges G {W'}) := by simpa using hd
  have hp := Packing.single hW.triangle
  have hq : Packing G Q := hp.union (Packing.single hW'.triangle) hg
  have hc : Q.card = 2 := by
    unfold Q
    rw [Finset.card_union_of_disjoint (hp.disjoint_of_edges hg)]
    simp
  have hs : Supplied G F D X Q := by
    intro S hS
    rcases Finset.mem_union.mp hS with hS|hS
    · rw [Finset.mem_singleton.mp hS]
      exact ⟨i, Finset.mem_filter.mpr ⟨hi,Finset.mem_singleton_self _⟩,hW⟩
    · rw [Finset.mem_singleton.mp hS]
      exact ⟨j, Finset.mem_filter.mpr ⟨hj,Finset.mem_singleton.mpr ho.symm⟩,hW'⟩
  apply hn
  apply h.augment hx hq (by simp [hc,X]) (h.supplied_avoids hs) (edges G Q \ edges G R) ∅
    Finset.subset_union_left hs.carried
  have h3 : (lost F D X).card ≤ 3 := h.lost_single (h.valid _ hi).owned
  have h2 := h.supplied_free hs
  rw [Finset.card_empty]
  omega

/-- The extra triangle J can cost two marks per free edge, while each
replacement costs at most two incident marks besides the one removed. -/
theorem Family.augment_face (h : Family G R F D) (hs : X ⊆ R)
    (hJ : G.IsNClique 3 J) (hd : Disjoint (edges G (R \ X)) (triangleEdges G J))
    (hx : ∀ T ∈ X, Meet G T J) (hl : (lost F D X).card ≤ X.card)
    (hQ : Packing G Q) (hc : Q.card = X.card)
    (hq : Supplied G F D X Q) (ha : Disjoint (edges G Q) (triangleEdges G J)) :
    Augmentable G R F D := by
  have hd' : Disjoint (edges G Q) (edges G {J}) := by simpa using ha
  have hp := hQ.union (Packing.single hJ) hd'
  have hcard : (Q ∪ {J}).card = X.card + 1 := by
    rw [Finset.card_union_of_disjoint (hQ.disjoint_of_edges hd'),hc,Finset.card_singleton]
  have hr : Disjoint (edges G (R \ X)) (edges G (Q ∪ {J})) := by
    rw [edges_union,edges_singleton,Finset.disjoint_union_right]
    exact ⟨h.supplied_avoids hq,hd⟩
  apply h.augment hs hp hcard hr (edges G Q \ edges G R) (triangleEdges G J \ edges G R)
    _ hq.carried
  · have h2 := h.supplied_free hq
    have h3 := triangleEdges_card_le_three hJ
    have htot := Finset.card_sdiff_add_card_inter (triangleEdges G J) (edges G R)
    have hm (T : X) : ∃ e : ↥(triangleEdges G J ∩ edges G R), e.val ∈ triangleEdges G T := by
      obtain ⟨e,he,hf⟩ := meet_iff.mp (hx _ T.property)
      exact ⟨⟨e,Finset.mem_inter.mpr ⟨hf,mem_edges.mpr ⟨_,hs T.property,he⟩⟩⟩,he⟩
    choose f hf using hm
    have hhit : X.card ≤ (triangleEdges G J ∩ edges G R).card := by
      apply Finset.card_le_card_of_injective (f := f)
      intro t t' heq
      apply Subtype.ext
      by_contra hne
      have he := hf t
      rw [heq] at he
      exact Finset.disjoint_left.mp (h.pack.edges_disjoint (hs t.property) (hs t'.property) hne)
        he (hf t')
    omega
  · rw [edges_union,edges_singleton]
    intro e he
    simp only [Finset.mem_sdiff,Finset.mem_union] at he ⊢
    tauto

end Tuza.Marked
