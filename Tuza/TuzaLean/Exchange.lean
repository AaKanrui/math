import TuzaLean.Graph

/-!
# Exchanges between actual triangle packings

`Packing.exchange_bound` is the Hall-type obstruction used when an outer
page or a source is substituted for several roots. `regional_obstruction`
is the independent-region argument of Vuong, arXiv:2612.12882v1, Lemma 2.2,
in a form valid with a whole external packing rather than a single face.
-/

noncomputable section

namespace Tuza

open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T U : Finset V}
  {P Q R : Finset (Finset V)} {e : Sym2 V}

/-- The union of the edges of all chosen triangles. -/
def edges (G : SimpleGraph V) (P : Finset (Finset V)) : Finset (Sym2 V) :=
  P.biUnion (triangleEdges G)

@[simp] theorem mem_edges : e ∈ edges G P ↔ ∃ T ∈ P, e ∈ triangleEdges G T :=
  Finset.mem_biUnion

@[simp] theorem edges_empty : edges G ∅ = ∅ := by simp [edges]
@[simp] theorem edges_singleton : edges G {T} = triangleEdges G T := by simp [edges]
@[simp] theorem edges_union : edges G (P ∪ Q) = edges G P ∪ edges G Q := by
  ext
  simp only [mem_edges, Finset.mem_union]
  constructor
  · rintro ⟨T, ht|ht, he⟩
    · exact Or.inl ⟨T,ht,he⟩
    · exact Or.inr ⟨T,ht,he⟩
  · rintro (⟨T,ht,he⟩|⟨T,ht,he⟩)
    · exact ⟨T,Or.inl ht,he⟩
    · exact ⟨T,Or.inr ht,he⟩

theorem edges_mono (h : P ⊆ Q) : edges G P ⊆ edges G Q := by
  intro e he
  obtain ⟨T, ht, hE⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨T, h ht, hE⟩

theorem edges_graph (he : e ∈ edges G P) : e ∈ G.edgeSet := by
  obtain ⟨T, _, he⟩ := mem_edges.mp he
  exact (mem_triangleEdges.mp he).1

theorem triangleEdges_nonempty (ht : G.IsNClique 3 T) : (triangleEdges G T).Nonempty := by
  obtain ⟨a,b,c,hab,_,_,rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
  exact ⟨s(a,b), mem_triangleEdges.mpr ⟨G.mem_edgeSet.mpr hab,
    by simp [Supports, Sym2.mem_iff, forall_eq_or_imp]⟩⟩

theorem Packing.edges_disjoint (hP : Packing G P) (ht : T ∈ P) (hu : U ∈ P) (hne : T ≠ U) :
    Disjoint (triangleEdges G T) (triangleEdges G U) := by
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨hg, hT⟩ := mem_triangleEdges.mp he
  exact hP.2 T ht U hu hne e hg hT (mem_triangleEdges.mp hf).2

theorem Packing.of_subset (hP : Packing G P) (hs : Q ⊆ P) : Packing G Q := by
  exact ⟨fun _ ht => hP.1 _ (hs ht),
    fun _ ht _ hu hne => hP.2 _ (hs ht) _ (hs hu) hne⟩

theorem Packing.empty (G : SimpleGraph V) : Packing G ∅ := by simp [Packing]

theorem Packing.single (ht : G.IsNClique 3 T) : Packing G {T} := by
  simp [Packing, ht]

theorem Packing.union (hP : Packing G P) (hQ : Packing G Q)
    (hdis : Disjoint (edges G P) (edges G Q)) : Packing G (P ∪ Q) := by
  constructor
  · intro T ht
    exact (Finset.mem_union.mp ht).elim (hP.1 T) (hQ.1 T)
  intro T ht U hu hne e he hs hf
  have ht' := mem_triangleEdges.mpr (show e ∈ G.edgeSet ∧ Supports T e from ⟨he,hs⟩)
  have hu' := mem_triangleEdges.mpr (show e ∈ G.edgeSet ∧ Supports U e from ⟨he,hf⟩)
  rcases Finset.mem_union.mp ht with ht | ht <;> rcases Finset.mem_union.mp hu with hu | hu
  · exact hP.2 T ht U hu hne e he hs hf
  · exact Finset.disjoint_left.mp hdis (mem_edges.mpr ⟨T,ht,ht'⟩) (mem_edges.mpr ⟨U,hu,hu'⟩)
  · exact Finset.disjoint_left.mp hdis (mem_edges.mpr ⟨U,hu,hu'⟩) (mem_edges.mpr ⟨T,ht,ht'⟩)
  · exact hQ.2 T ht U hu hne e he hs hf

theorem Packing.disjoint_of_edges (hP : Packing G P)
    (hdis : Disjoint (edges G P) (edges G Q)) : Disjoint P Q := by
  refine Finset.disjoint_left.mpr ?_
  intro T ht hu
  obtain ⟨e, he⟩ := triangleEdges_nonempty (hP.1 T ht)
  exact Finset.disjoint_left.mp hdis (mem_edges.mpr ⟨T,ht,he⟩) (mem_edges.mpr ⟨T,hu,he⟩)

/-- No packing can replace fewer roots by more edge-disjoint triangles.
The inserted family need not be disjoint from the removed roots. -/
theorem Packing.exchange_bound (hP : Packing G P)
    (hmax : ∀ P', Packing G P' → P'.card ≤ P.card)
    (hQ : Packing G Q) (hR : R ⊆ P)
    (hdis : Disjoint (edges G (P \ R)) (edges G Q)) :
    Q.card ≤ R.card := by
  have hp := hP.of_subset (Finset.sdiff_subset (t := R))
  have h := hmax _ (hp.union hQ hdis)
  rw [Finset.card_union_of_disjoint (hp.disjoint_of_edges hdis),
    Finset.card_sdiff hR] at h
  omega

/-- The roots that contain an edge of the new family. -/
def touched (G : SimpleGraph V) (P Q : Finset (Finset V)) : Finset (Finset V) :=
  P.filter fun T => ¬ Disjoint (triangleEdges G T) (edges G Q)

@[simp] theorem mem_touched : T ∈ touched G P Q ↔
    T ∈ P ∧ ¬ Disjoint (triangleEdges G T) (edges G Q) :=
  Finset.mem_filter

theorem touched_subset : touched G P Q ⊆ P := Finset.filter_subset _ _

theorem Packing.hall (hP : Packing G P)
    (hmax : ∀ P', Packing G P' → P'.card ≤ P.card)
    (hQ : Packing G Q) : Q.card ≤ (touched G P Q).card := by
  apply hP.exchange_bound hmax hQ touched_subset
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨T, ht, hs⟩ := mem_edges.mp he
  obtain ⟨hp, hn⟩ := Finset.mem_sdiff.mp ht
  exact hn (mem_touched.mpr ⟨hp, fun hd => Finset.disjoint_left.mp hd hs hf⟩)

variable {I : Type*} {S : Finset I} {D : I → Finset (Sym2 V)} {d : I → ℕ}

/-- Independently assemble local packings whose domains are disjoint,
keeping all their edges outside a specified forbidden set. -/
theorem assemble_regions (X : Finset (Sym2 V))
    (hD : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hchoice : ∀ i ∈ S, ∃ P, Packing G P ∧ P.card = d i ∧
      edges G P ⊆ D i ∧ Disjoint (edges G P) X) :
    ∃ P, Packing G P ∧ P.card = ∑ i ∈ S, d i ∧
      edges G P ⊆ S.biUnion D ∧ Disjoint (edges G P) X := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Packing.empty G, by simp⟩
  | @insert i S hi ih =>
    have hs : S ⊆ insert i S := Finset.subset_insert _ _
    have hi' : i ∈ insert i S := Finset.mem_insert_self _ _
    obtain ⟨Q, hQ, hq, hqD, hqX⟩ := hchoice i hi'
    obtain ⟨P, hP, hp, hpD, hpX⟩ :=
      ih (fun _ a _ b => hD _ (hs a) _ (hs b)) (fun _ a => hchoice _ (hs a))
    have hdis : Disjoint (edges G Q) (edges G P) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he hf
      obtain ⟨j,hj,hf'⟩ := Finset.mem_biUnion.mp (hpD hf)
      exact Finset.disjoint_left.mp (hD i hi' j (hs hj) (by rintro rfl; contradiction))
        (hqD he) hf'
    refine ⟨Q ∪ P, hQ.union hP hdis, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (hQ.disjoint_of_edges hdis), hp, hq, Finset.sum_insert hi]
    · rw [edges_union, Finset.biUnion_insert]
      exact Finset.union_subset_union hqD hpD
    · rw [edges_union]
      exact Finset.disjoint_union_left.mpr ⟨hqX, hpX⟩

/-- Global form of the region obstruction: too many triangles in an
external packing force one remaining region to meet it in every option. -/
theorem regional_obstruction {k : ℕ} (hk : PackingNumber G k)
    (hD : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hQ : Packing G Q) (hsize : k < (∑ i ∈ S, d i) + Q.card) :
    ∃ i ∈ S, ∀ P, Packing G P → P.card = d i → edges G P ⊆ D i →
      ¬ Disjoint (edges G P) (edges G Q) := by
  by_contra! hn
  obtain ⟨P, hP, hp, _, hdis⟩ := assemble_regions (edges G Q) hD hn
  have h := hk.2 _ (hP.union hQ hdis)
  rw [Finset.card_union_of_disjoint (hP.disjoint_of_edges hdis), hp] at h
  omega

/-- A triangle is anchored in some region (Vuong, Lemma 2.2(a)). -/
theorem anchored {k : ℕ} (hk : PackingNumber G k)
    (hD : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hsum : (∑ i ∈ S, d i) = k) (ht : G.IsNClique 3 T) :
    ∃ i ∈ S, ∀ P, Packing G P → P.card = d i → edges G P ⊆ D i →
      ¬ Disjoint (edges G P) (triangleEdges G T) := by
  simpa only [edges_singleton] using
    (regional_obstruction (d := d) hk hD (Packing.single ht) (by simp [hsum]))

/-- A larger packing within one enlarged region forces its added edges to
block every option in another region (Vuong, Lemma 2.2(b)). -/
theorem forced_other_region {k : ℕ} (hk : PackingNumber G k)
    (hD : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hsum : (∑ i ∈ S, d i) = k) {i : I} (hi : i ∈ S)
    (hQ : Packing G Q) (hsize : d i < Q.card)
    {X : Finset (Sym2 V)} (hX : edges G Q ⊆ D i ∪ X) :
    ∃ j ∈ S, j ≠ i ∧ ∀ P, Packing G P → P.card = d j → edges G P ⊆ D j →
      ¬ Disjoint (edges G P) X := by
  have hs : S.erase i ⊆ S := Finset.erase_subset _ _
  have hsize' : k < (∑ j ∈ S.erase i, d j) + Q.card := by
    have h := Finset.sum_erase_add _ d hi
    omega
  obtain ⟨j,hj,hblock⟩ := regional_obstruction hk
    (fun _ a _ b => hD _ (hs a) _ (hs b)) hQ hsize'
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  refine ⟨j, hj', hne, ?_⟩
  intro P hp hcard hsub hdis
  apply hblock P hp hcard hsub
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  exact (Finset.mem_union.mp (hX hf)).elim
    (Finset.disjoint_left.mp (hD j hj' i hi hne) (hsub he))
    (Finset.disjoint_left.mp hdis he)

#print axioms Packing.exchange_bound
#print axioms Packing.hall
#print axioms anchored
#print axioms forced_other_region

end Tuza
