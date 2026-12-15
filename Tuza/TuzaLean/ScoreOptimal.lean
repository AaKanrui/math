import TuzaLean.FaceAverage

/-!
# One optimal triple works for every subsequent grouping

After the original four coordinates have been optimized, fix O,A and
maximize `2v + 2c₁U + 3c₃` over the remaining choices of residual packing.
All these numbers are independent of any grouping. Applying
`Optimal.face_choice` to an arbitrary grouping of this maximizer now
bounds the number of its distinct hinges directly. Thus no random
variable for the regrouped hinge count is needed.
-/

noncomputable section
namespace Tuza
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {O A P Q : Finset (Finset V)} {k : ℕ}

structure ScoreOptimal (G : SimpleGraph V) (O A P : Finset (Finset V)) : Prop
    extends Optimal G O A P where
  best : ∀ Q, Optimal G O A Q → faceScore G O A (A ∪ Q) ≤ faceScore G O A (A ∪ P)

theorem Optimal.score_bound (h : Optimal G O A P) :
    faceScore G O A (A ∪ P) ≤ 7 * O.card := by
  have hv : (privateLinks G O A (A ∪ P)).card ≤ O.card :=
    (Finset.card_filter_le _ _).trans (h.outer.max _ h.combined)
  have hu := Finset.card_filter_le O (fun T => T ∉ touched G O A ∧ OneBlue G (A ∪ P) T)
  have hc := Finset.card_filter_le O (ThreeBlue G (A ∪ P))
  unfold faceScore
  omega

theorem Optimal.maximize_faces (h : Optimal G O A P) :
    ∃ Q, ScoreOptimal G O A Q ∧ Q.card = P.card ∧
      (Q.filter (TwoBlue G O)).card = (P.filter (TwoBlue G O)).card := by
  let f (n : ℕ) := ∃ Q, Optimal G O A Q ∧ faceScore G O A (A ∪ Q) = n
  have hw : f (faceScore G O A (A ∪ P)) := ⟨P,h,rfl⟩
  have htop : f (Nat.findGreatest f (7 * O.card)) := Nat.findGreatest_spec h.score_bound hw
  obtain ⟨Q,hq,hscore⟩ := htop
  have hs := le_antisymm (h.sourceMax hq.outer rfl hq.pack hq.avoid)
    (hq.sourceMax h.outer rfl h.pack h.avoid)
  refine ⟨Q,⟨hq,?_⟩,le_antisymm (h.extensionMax hq.outer rfl hq.pack hq.avoid hs)
    (hq.extensionMax h.outer rfl h.pack h.avoid hs.symm),hs⟩
  intro R hr
  rw [hscore]
  exact Nat.le_findGreatest hr.score_bound (show f _ from ⟨R,hr,rfl⟩)

theorem score_optimal_exists (hk : PackingNumber G k) :
    ∃ O A P, ScoreOptimal G O A P ∧ O.card = k := by
  obtain ⟨O,A,P,h,he⟩ := optimal_exists hk
  obtain ⟨Q,hq,_,_⟩ := h.maximize_faces
  exact ⟨O,A,Q,hq,he⟩

/-- An arbitrary collection of private marks suffices, in particular
those arising as singleton groups. A repeated hinge counts only once. -/
theorem ScoreOptimal.hinges (h : ScoreOptimal G O A P) (M : I → Marked.Mark V) (S : Finset I)
    (hv : ∀ i ∈ S, Marked.Private G O (A ∪ P) (M i))
    (hb : ∀ i ∈ S, TwoBlue G O (M i).owner)
    (ho : Set.InjOn (fun i => (M i).owner) S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i).sides (M j).sides) :
    4 * (S.image fun i => (M i).hinge).card ≤ faceScore G O A (A ∪ P) := by
  obtain ⟨Q,hQ,hscore⟩ := h.toOptimal.face_choice M S hv hb ho hs
  exact hscore.trans (h.best Q hQ)

#print axioms Optimal.maximize_faces
#print axioms score_optimal_exists
#print axioms ScoreOptimal.hinges

end Tuza
