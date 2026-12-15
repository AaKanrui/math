import TuzaLean.MarkedExchange

/-!
# The marked-packing cover bound

This is Lemma 7.2 of Vuong, arXiv:2612.12882v1. We induct on a bound
for the number of further augmentations rather than invoke maximality of a
second packing. Every surviving mark keeps its original labels.
-/

noncomputable section
namespace Tuza.Marked
open scoped Classical BigOperators

variable {V ι : Type*} {G : SimpleGraph V} {J T : Finset V}
  {R X : Finset (Finset V)} {F : ι → Mark V} {D : Finset ι}

def candidate (G : SimpleGraph V) (R : Finset (Finset V))
    (F : ι → Mark V) (D : Finset ι) : Finset (Sym2 V) :=
  (edges G (R \ D.image (fun i => (F i).owner)) ∪
    D.biUnion (fun i => (F i).pair)).filter (· ∈ G.edgeSet)

theorem Family.candidate_card (h : Family G R F D) (hn : ¬ Augmentable G R F D) :
    (candidate G R F D).card + D.card ≤ 3 * R.card := by
  let A := D.image (fun i => (F i).owner)
  have hs : A ⊆ R := Finset.image_subset_iff.mpr fun i hi => (h.valid _ hi).owned
  have hc : A.card = D.card := Finset.card_image_iff.mpr (h.owner_inj hn)
  have h₁ : (edges G (R \ A)).card ≤ (R \ A).card * 3 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun T ht =>
      triangleEdges_card_le_three (h.pack.1 _ (Finset.mem_sdiff.mp ht).1))
  have h₂ : (D.biUnion (fun i => (F i).pair)).card ≤ D.card * 2 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun i _ => Finset.card_le_two)
  have h₃ : (candidate G R F D).card ≤
      (edges G (R \ A)).card + (D.biUnion (fun i => (F i).pair)).card :=
    (Finset.card_filter_le _ _).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff hs] at h₁
  have := Finset.card_le_card hs
  omega

/-- A miss at the proposed cover always yields an augmentation. -/
theorem Family.miss (h : Family G R F D) (hn : ¬ Augmentable G R F D)
    (hJ : G.IsNClique 3 J) (hmiss : Disjoint (triangleEdges G J) (candidate G R F D)) :
    False := by
  let X := touched G R {J}
  have hs : X ⊆ R := touched_subset
  have hx (T) (ht : T ∈ X) : Meet G T J := by
    rw [mem_touched,edges_singleton] at ht
    exact ht.2
  have hd : Disjoint (edges G (R \ X)) (triangleEdges G J) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨T,ht,he⟩ := mem_edges.mp he
    obtain ⟨ht,hu⟩ := Finset.mem_sdiff.mp ht
    apply hu
    rw [mem_touched,edges_singleton]
    exact ⟨ht,Finset.not_disjoint_iff.mpr ⟨e,he,hf⟩⟩
  have hl : (lost F D X).card ≤ X.card := by
    apply Finset.card_le_card_of_injOn (fun i => (F i).owner)
    · exact fun _ hi => (Finset.mem_filter.mp hi).2
    · exact fun _ hi _ hj =>
        h.owner_inj hn (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1
  have choose_owner (T : X) : ∃ i ∈ D, (F i).owner = T.val := by
    by_contra hno
    have ht : T.val ∈ R \ D.image (fun i => (F i).owner) :=
      Finset.mem_sdiff.mpr ⟨hs T.property,fun he => hno (Finset.mem_image.mp he)⟩
    obtain ⟨e,he,hf⟩ := meet_iff.mp (hx _ T.property)
    exact Finset.disjoint_left.mp hmiss hf (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (mem_edges.mpr ⟨_,ht,he⟩),(mem_triangleEdges.mp hf).1⟩)
  choose f hf ho using choose_owner
  have hhit (T : X) : Meet G (F (f T)).owner J := by
    rw [ho]
    exact hx _ T.property
  have choose_repl (T : X) : ∃ W, Replacement G (F (f T)) J W := by
    apply (h.valid _ (hf T)).replace h.pack hJ (hhit T)
    refine Finset.disjoint_left.mpr ?_
    intro e he hf'
    exact Finset.disjoint_left.mp hmiss he (Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hf T,hf'⟩),(mem_triangleEdges.mp he).1⟩)
  choose w hw using choose_repl
  have hap (S T : X) (hne : S ≠ T) :
      Disjoint (triangleEdges G (w S)) (triangleEdges G (w T)) := by
    apply h.replacements_disjoint (hf S) (hf T) _ hJ (hhit S) (hhit T) (hw S) (hw T)
    rw [ho,ho]
    exact fun he => hne (Subtype.ext he)
  have hinj : Function.Injective w := by
    intro S T heq
    by_contra hne
    obtain ⟨e,he⟩ := triangleEdges_nonempty (hw S).triangle
    exact Finset.disjoint_left.mp (hap S T hne) he (heq ▸ he)
  let Q := Finset.univ.image w
  have hcard : Q.card = X.card := by
    unfold Q
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_coe]
  have hQ : Packing G Q := by
    constructor
    · intro W hW
      obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hW
      exact (hw T).triangle
    intro W hW U hU hne e he hs hsu
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hW
    obtain ⟨S,_,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.disjoint_left.mp (hap T S (fun ha => hne (congrArg w ha)))
      (mem_triangleEdges.mpr ⟨he,hs⟩) (mem_triangleEdges.mpr ⟨he,hsu⟩)
  have hq : Supplied G F D X Q := by
    intro W hW
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hW
    exact ⟨f T,Finset.mem_filter.mpr ⟨hf T,by rw [ho]; exact T.property⟩,(hw T).toSupply⟩
  have ha : Disjoint (edges G Q) (triangleEdges G J) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨W,hW,he⟩ := mem_edges.mp he
    obtain ⟨T,_,rfl⟩ := Finset.mem_image.mp hW
    exact Finset.disjoint_left.mp (hw T).avoids he hf
  exact hn (h.augment_face hs hJ hd hx hl hQ hcard hq ha)

theorem Family.covers (h : Family G R F D) (hn : ¬ Augmentable G R F D) :
    Cover G (candidate G R F D) := by
  refine ⟨fun _ he => (Finset.mem_filter.mp he).2,?_⟩
  intro J hJ
  by_contra hno
  apply h.miss hn hJ
  exact Finset.disjoint_left.mpr fun e he hf => hno ⟨e,hf,(mem_triangleEdges.mp he).2⟩

/-- Strong form of Vuong's marked-packing lemma: exhibited cover and
packing, assuming only a finite upper bound on packing size. -/
theorem Family.improve {k : ℕ} (h : Family G R F D)
    (hk : ∀ P, Packing G P → P.card ≤ k) :
    ∃ C P, Cover G C ∧ Packing G P ∧ C.card + 9 * R.card + D.card ≤ 12 * P.card := by
  suffices ∀ d, k ≤ R.card + d →
      ∃ C P, Cover G C ∧ Packing G P ∧ C.card + 9 * R.card + D.card ≤ 12 * P.card by
    exact this k (by omega)
  intro d
  induction d generalizing R D with
  | zero =>
    intro hd
    have hn : ¬ Augmentable G R F D := by
      rintro ⟨S,U,ha,hc,_⟩
      have := hk S ha.pack
      omega
    exact ⟨_,_,h.covers hn,h.pack,by have := h.candidate_card hn; omega⟩
  | succ d ih =>
    intro hd
    by_cases hn : Augmentable G R F D
    · obtain ⟨S,U,ha,hc,hl⟩ := hn
      obtain ⟨C,P,hC,hP,hv⟩ := ih ha (by omega)
      exact ⟨C,P,hC,hP,by omega⟩
    · exact ⟨_,_,h.covers hn,h.pack,by have := h.candidate_card hn; omega⟩

/-- Vuong, Lemma 7.2, equation (6). -/
theorem Family.bound {k tau : ℕ} (h : Family G R F D)
    (hk : PackingNumber G k) (ht : CoverNumber G tau) :
    tau + 9 * R.card + D.card ≤ 12 * k := by
  obtain ⟨C,P,hC,hP,hv⟩ := h.improve hk.2
  have := hk.2 P hP
  have := ht.2 C hC
  omega

#print axioms Tuza.Marked.Family.improve
#print axioms Tuza.Marked.Family.bound

end Tuza.Marked
