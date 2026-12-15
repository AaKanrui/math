import TuzaLean.FaceStats

/-!
# A single graph state for the charged certificate

Choose the face-score maximizer *before* making any grouping. Thus both
D and D₀ use the current number of distinct private hinges. The average
over opposite face choices is used only to prove the bound on this one
state. All casts below are of exact (non-truncated) cardinality identities.
-/

noncomputable section
namespace Tuza.FaceStats
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {tau jH x r d : ℕ}

def gap (G : SimpleGraph V) (O A P : Finset (Finset V)) (tau jH : ℕ) :=
  4 * O.card + 6 * (O.card - (A.card + P.card)) -
    (tau + 2 * A.card + (P.filter (TwoBlue G O)).card + jH)

def state (G : SimpleGraph V) (O A P : Finset (Finset V)) (tau jH x r d : ℕ) :
    ChargedCertificate.State :=
  { a := A.card
    m := P.card
    p := (P.filter (TwoBlue G O)).card
    D₀ := gap G O A P tau jH
    alpha := alpha G O A P tau
    x := x
    c₃ := c₃ G O A P
    D := gap G O A P tau jH
    sigma := sigma G O A P
    r := r
    d := d
    v := v G O A P }

theorem state_D₀ (G : SimpleGraph V) (O A P : Finset (Finset V)) (tau jH x r d : ℕ) :
    (state G O A P tau jH x r d).D₀ = (state G O A P tau jH x r d).D := rfl

/-- Exact count for the marked inequality, before subtracting c₃. -/
structure GapBound (G : SimpleGraph V) (O A P : Finset (Finset V)) (tau jH : ℕ) : Prop where
  exact_sum : gap G O A P tau jH +
      (tau + 2 * A.card + (P.filter (TwoBlue G O)).card + jH) =
      4 * O.card + 6 * (O.card - (A.card + P.card))
  enough : c₃ G O A P ≤ gap G O A P tau jH

theorem gap_bound (h : Optimal G O A P) (ht : CoverNumber G tau)
    {M : I → Marked.Mark V} {S : Finset I}
    (hv : ∀ i ∈ S, Marked.Private G O (A ∪ P) (M i))
    (ho : Set.InjOn (fun i => (M i).owner) S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i).sides (M j).sides) :
    GapBound G O A P tau (S.image fun i => (M i).hinge).card := by
  have hm := h.marked_slack ht hv ho hs
  rw [h.parameters.1] at hm
  constructor
  · exact Nat.sub_add_cancel (by omega)
  · unfold c₃ gap
    omega

theorem state_eta (h : Optimal G O A P) :
    ChargedCertificate.eta O.card (state G O A P tau jH x r d) =
      ↑(O.card - (A.card + P.card)) := by
  rw [Nat.cast_sub h.parameters.2, Nat.cast_add]
  simp only [ChargedCertificate.eta,state]
  ring

theorem state_hinges (h : Optimal G O A P) (hg : GapBound G O A P tau jH) :
    (jH : ℝ) = ChargedCertificate.j O.card tau (state G O A P tau jH x r d) -
      (state G O A P tau jH x r d).D₀ := by
  have hm := congrArg (fun n : ℕ => (n : ℝ)) hg.exact_sum
  push_cast at hm
  unfold ChargedCertificate.j
  rw [state_eta h]
  simp only [state]
  linarith

theorem state_t (G : SimpleGraph V) (O A P : Finset (Finset V)) (tau jH x r d : ℕ) :
    ChargedCertificate.t (state G O A P tau jH x r d) = ↑(t G O P) := by
  unfold t
  rw [Nat.cast_sub (Finset.card_filter_le _ _)]
  rfl

theorem alpha_exact (ha : tau + A.card + u G O A P ≤ 3 * O.card) :
    alpha G O A P tau + (tau + A.card + u G O A P) = 3 * O.card :=
  Nat.sub_add_cancel ha

theorem state_u (ha : tau + A.card + u G O A P ≤ 3 * O.card) :
    ChargedCertificate.u O.card tau (state G O A P tau jH x r d) = ↑(u G O A P) := by
  have hm := congrArg (fun n : ℕ => (n : ℝ)) (alpha_exact ha)
  push_cast at hm
  simp only [ChargedCertificate.u,state]
  linarith

theorem state_cp (h : Optimal G O A P) (ha : tau + A.card + u G O A P ≤ 3 * O.card) :
    ChargedCertificate.cp O.card tau (state G O A P tau jH x r d) = ↑(cp G O A P) := by
  have hm := congrArg (fun n : ℕ => (n : ℝ)) (alpha_exact ha)
  have hs := congrArg (fun n : ℕ => (n : ℝ)) (sigma_exact h)
  unfold t at hs
  push_cast at hm hs
  rw [Nat.cast_sub (Finset.card_filter_le _ _)] at hs
  simp only [ChargedCertificate.cp,ChargedCertificate.j,ChargedCertificate.eta,state]
  linarith

theorem state_cu (h : Optimal G O A P) (ha : tau + A.card + u G O A P ≤ 3 * O.card) :
    ChargedCertificate.cu O.card tau (state G O A P tau jH x r d) = ↑(cu G O A P) := by
  have hp := state_cp (jH:=jH) (x:=x) (r:=r) (d:=d) h ha
  have hn := h.occupied_identity
  rw [h.parameters.1,← paired_split] at hn
  change 2 * O.card + c₃ G O A P + 2 * A.card + _ = _ at hn
  have hs := congrArg (fun n : ℕ => (n : ℝ)) hn
  push_cast at hs
  simp only [ChargedCertificate.cp,ChargedCertificate.cu,ChargedCertificate.j,
    ChargedCertificate.eta,state] at hp ⊢
  linarith

theorem face_counts (h : Optimal G O A P) (ha : tau + A.card + u G O A P ≤ 3 * O.card)
    (hg : GapBound G O A P tau jH) :
    ChargedCertificate.FaceCounts G O A (A ∪ P) O.card tau jH (state G O A P tau jH x r d) :=
  ⟨rfl,(state_cu h ha).symm,rfl,state_hinges h hg⟩


/-- The only pointwise estimates not already supplied by the choice of
the optimal packing and the private marks. All are natural inequalities,
with no division and no assumptions on real-valued witness variables. -/
structure Estimates (G : SimpleGraph V) (O A P : Finset (Finset V))
    (tau jH x r d : ℕ) : Prop where
  link : tau + A.card + u G O A P ≤ 3 * O.card
  region : tau + A.card + u G O A P + t G O P ≤ 3 * O.card + sigma G O A P
  matching : cp G O A P + v G O A P + t G O P ≤
    x + 2 * alpha G O A P tau + r + sigma G O A P
  boundary : 27 * tau + 12 * (O.card - (A.card + P.card)) + 9 * r + d +
    3 * gap G O A P tau jH + 2 * alpha G O A P tau + 2 * x ≤ 72 * O.card
  charge : 27 * tau + 12 * (O.card - (A.card + P.card)) + 5 * r + d +
    3 * gap G O A P tau jH + 2 * alpha G O A P tau + 2 * u G O A P ≤ 72 * O.card

theorem pointwise (h : Optimal G O A P) (hg : GapBound G O A P tau jH)
    (he : Estimates G O A P tau jH x r d) :
    ChargedCertificate.Pointwise O.card tau (state G O A P tau jH x r d) := by
  constructor
  · rw [state_eta h]
    exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · have hb := (Nat.cast_le (α:=ℝ)).mpr he.boundary
    push_cast at hb
    unfold ChargedCertificate.g ChargedCertificate.delta
    rw [state_eta h]
    simp only [state]
    linarith
  · have hb := (Nat.cast_le (α:=ℝ)).mpr he.matching
    push_cast at hb
    unfold ChargedCertificate.matchingSlack
    rw [state_cp h he.link,state_t]
    simp only [state]
    linarith
  · rw [state_D₀,sub_self]
  · exact sub_nonneg.mpr ((Nat.cast_le (α:=ℝ)).mpr hg.enough)
  · have hreg := he.region
    have hlink := alpha_exact he.link
    have hn : t G O P ≤ alpha G O A P tau + sigma G O A P := by omega
    rw [state_t]
    exact sub_nonneg.mpr (by simpa only [Nat.cast_add,state] using
      (Nat.cast_le (α:=ℝ)).mpr hn)
  · have hb := (Nat.cast_le (α:=ℝ)).mpr he.charge
    push_cast at hb
    unfold ChargedCertificate.chargeSlack ChargedCertificate.g ChargedCertificate.delta
    rw [state_eta h,state_u he.link]
    simp only [state]
    linarith

/-- A single maximizer gives the full numerical certificate provided the
two cover estimates, matching, and two boundary estimates are available. -/
theorem certificate (h : ScoreOptimal G O A P) (ht : CoverNumber G tau)
    {M : I → Marked.Mark V} {S : Finset I}
    (hv : ∀ i ∈ S, Marked.Private G O (A ∪ P) (M i))
    (hb : ∀ i ∈ S, TwoBlue G O (M i).owner)
    (ho : Set.InjOn (fun i => (M i).owner) S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i).sides (M j).sides)
    (he : Estimates G O A P tau (S.image fun i => (M i).hinge).card x r d) :
    HasChargedCertificate O.card tau := by
  have hg := gap_bound h.toOptimal ht hv ho hs
  exact (face_counts h.toOptimal he.link hg).certificate
    (h.hinges M S hv hb ho hs) (pointwise h.toOptimal hg he)

#print axioms state_hinges
#print axioms face_counts
#print axioms pointwise
#print axioms certificate

end Tuza.FaceStats
