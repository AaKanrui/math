import TuzaLean.RootOccupancy
import TuzaLean.HingeFamily

/-!
# Graph-level form of Addendum E's averaging argument

`opposite_average` proves the required inequality for two complementary
outcomes. In particular one of the two is good, so an existential
formulation of the pointwise estimates also suffices. The main theorem
`Optimal.face_choice` takes an optimal triple and a collection of
private marks. It chooses one per distinct hinge, produces another
optimal triple, and proves the critical inequality on the new triple.
It does not assume the new grouping has the same number of hinges.
-/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V I : Type*} {G : SimpleGraph V} {O A B P K : Finset (Finset V)}
  {T R : Finset V}

/-- Meeting a root is sharing a blue edge, not just a vertex. -/
theorem meet_root_iff_blue (hr : R ∈ O) :
    Meet G R T ↔ ∃ e ∈ triangleEdges G R, e ∈ triangleEdges G T ∩ edges G O := by
  constructor
  · rintro hm
    obtain ⟨e,he,hf⟩ := meet_iff.mp hm
    exact ⟨e,he,Finset.mem_inter.mpr ⟨hf,mem_edges.mpr ⟨R,hr,he⟩⟩⟩
  rintro ⟨e,he,hf⟩
  exact meet_iff.mpr ⟨e,he,(Finset.mem_inter.mp hf).1⟩

/-- Counting by current source owners: no outer page is a source, and
the witnesses to privacy are not counted with multiplicity. -/
theorem Outer.privateLinks_eq (h : Outer G O A) (P : Finset (Finset V)) :
    privateLinks G O A (A ∪ P) = (P.filter (TwoBlue G O)).filter fun T =>
      (∃ R ∈ touched G O A, Meet G R T) ∧
      (∃ m, Marked.Private G O (A ∪ P) m ∧ m.owner = T) := by
  rw [← h.filter_combined]
  ext T
  simp only [privateLinks,Finset.mem_filter,and_assoc]

/-- Twice the per-outcome positive part of the critical term:
`2v + 2c₁U + 3c₃`. All counts are taken on the actual graph. -/
def faceScore (G : SimpleGraph V) (O A K : Finset (Finset V)) : ℕ :=
  2 * (privateLinks G O A K).card +
  2 * (O.filter fun T => T ∉ touched G O A ∧ OneBlue G K T).card +
  3 * (O.filter (ThreeBlue G K)).card

namespace TetraFamily

variable [Fintype I] (F : TetraFamily G O A B I) {s₀ : I × Bool → Bool}

theorem score_lower (h : F.Optimal s₀) (s : I × Bool → Bool) :
    2 * (((F.roots h).pairedOccupied s : ℝ) + (F.roots h).oneUnpaired s +
      (3 / 2) * (F.roots h).saturated s) ≤ (faceScore G O A (F.outcome s) : ℝ) := by
  have hv := F.paired_injection h s (fun i => ⟨_, F.isPrivate s i, F.mark_owner s i⟩)
  have hv' : ((F.roots h).pairedOccupied s : ℝ) ≤
      ((privateLinks G O A (F.outcome s)).card : ℝ) := by exact_mod_cast hv
  rw [F.oneUnpaired_eq, F.saturated_eq]
  unfold faceScore
  push_cast
  linarith

/-- In the two complementary outcomes the *average* of
`v + c₁U + (3/2)c₃` is at least twice the number of blocks. -/
theorem opposite_average (h : F.Optimal s₀) :
    ∃ s, 8 * Fintype.card I ≤
      faceScore G O A (F.outcome s) + faceScore G O A (F.outcome (RootData.rev s)) := by
  obtain ⟨s,hs⟩ := (F.roots h).exists_average
  rw [Fintype.card_prod,Fintype.card_bool] at hs
  push_cast at hs
  have hv : 8 * (Fintype.card I : ℝ) ≤
      (faceScore G O A (F.outcome s) : ℝ) +
      (faceScore G O A (F.outcome (RootData.rev s)) : ℝ) := by
    linarith [F.score_lower h s, F.score_lower h (RootData.rev s)]
  exact ⟨s,by exact_mod_cast hv⟩

theorem good_face (h : F.Optimal s₀) :
    ∃ s, 4 * Fintype.card I ≤ faceScore G O A (F.outcome s) := by
  obtain ⟨s,hs⟩ := F.opposite_average h
  by_cases hn : 4 * Fintype.card I ≤ faceScore G O A (F.outcome s)
  · exact ⟨s,hn⟩
  · exact ⟨RootData.rev s, by omega⟩

end TetraFamily

/-- Switch the faces of one block per distinct hinge. This is a
subtraction-free, existential form of the averaged critical inequality.
Any valid pointwise grouping on the output packing may be used. -/
theorem Optimal.face_choice (hopt : Optimal G O A P) (M : I → Marked.Mark V) (S : Finset I)
    (hv : ∀ i ∈ S, Marked.Private G O (A ∪ P) (M i))
    (hb : ∀ i ∈ S, TwoBlue G O (M i).owner)
    (ho : Set.InjOn (fun i => (M i).owner) S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i).sides (M j).sides) :
    ∃ Q, Optimal G O A Q ∧
      4 * (S.image fun i => (M i).hinge).card ≤ faceScore G O A (A ∪ Q) := by
  obtain ⟨B,F,he,h⟩ := TetraFamily.of_hinges hopt M S hv hb ho hs
  obtain ⟨s,hgood⟩ := F.good_face h
  have ha : A ⊆ F.outcome s := F.pages.trans Finset.subset_union_left
  refine ⟨_,F.global_optimal_all hopt he s,?_⟩
  rw [Finset.union_sdiff_of_subset ha]
  rwa [Fintype.card_coe] at hgood

namespace ChargedCertificate

/-- Agreement between the three graph counts, the original number of
hinges, and the numerical certificate. -/
structure FaceCounts (G : SimpleGraph V) (O A K : Finset (Finset V))
    (k tau j₀ : ℕ) (y : State) : Prop where
  links : ((privateLinks G O A K).card : ℝ) = y.v
  unpaired : ((O.filter fun T => T ∉ touched G O A ∧ OneBlue G K T).card : ℝ) = cu k tau y
  full : ((O.filter (ThreeBlue G K)).card : ℝ) = y.c₃
  hinges : (j₀ : ℝ) = j k tau y - y.D₀

theorem FaceCounts.critical_nonneg {k tau j₀ : ℕ} {y : State}
    (h : FaceCounts G O A K k tau j₀ y) (hscore : 4 * j₀ ≤ faceScore G O A K) :
    0 ≤ critical k tau y := by
  have hreal : 4 * (j₀ : ℝ) ≤ (faceScore G O A K : ℝ) := by exact_mod_cast hscore
  unfold faceScore at hreal
  push_cast at hreal
  rw [h.links,h.unpaired,h.full,h.hinges] at hreal
  unfold critical
  linarith

theorem FaceCounts.certificate {k tau j₀ : ℕ} {y : State}
    (h : FaceCounts G O A K k tau j₀ y) (hscore : 4 * j₀ ≤ faceScore G O A K)
    (hp : Pointwise k tau y) : HasChargedCertificate k tau := by
  refine ⟨1,fun _ => 1,fun _ => y,fun _ => zero_le_one,
    by simp,fun _ => hp,?_⟩
  simpa using h.critical_nonneg hscore

end ChargedCertificate

#print axioms TetraFamily.opposite_average
#print axioms Optimal.face_choice
#print axioms ChargedCertificate.FaceCounts.certificate

end Tuza
