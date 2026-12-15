import TuzaLean.Retained
import TuzaLean.FaceStats

/-!
# Retaining disjoint double contacts (Addendum D)

Taking a triangle with two fresh incidences increases the total
by two. Every unselected triangle increases it by at most one.
Counting these increments avoids any choice of an ordering.
-/

noncomputable section
namespace Tuza
open Finset FaceStats
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P D B H U : Finset (Finset V)}
  {R T : Finset V}

theorem paired_contacts :
    touched G (touched G O A) {T} = touched G O {T} ∩ touched G O A := by
  ext R
  simp only [mem_touch_single,mem_inter]
  exact ⟨fun ⟨hr,hm⟩ => ⟨⟨touched_subset hr,hm⟩,hr⟩,fun ⟨⟨_,hm⟩,hr⟩ => ⟨hr,hm⟩⟩

private theorem fresh_doubles (U : Finset (Finset V))
    (hd : ∀ T ∈ D, (touched G H {T}).card ≤ 2) :
    ∃ B ⊆ D, (U ∪ touched G H D).card ≤ U.card + D.card + B.card ∧
      (∀ T ∈ B, (touched G H {T}).card = 2) ∧
      (∀ T ∈ B, Disjoint (touched G H {T}) U) ∧
      (∀ T ∈ B, ∀ R ∈ B, T ≠ R →
         Disjoint (touched G H {T}) (touched G H {R})) := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨∅,Subset.rfl,?_,by simp⟩
    have he : touched G H ∅ = ∅ := by ext; simp [mem_touched_iff]
    simp [he]
  | @insert T D hn ih =>
    obtain ⟨B,hB,hs,hc,hdis,hsep⟩ := ih (fun x hx => hd x (mem_insert_of_mem hx))
    let Z := U ∪ touched G H D
    let X := touched G H {T}
    have hx : X.card ≤ 2 := hd _ (mem_insert_self _ _)
    have he : U ∪ touched G H (insert T D) = Z ∪ X := by
      rw [show insert T D = D ∪ {T} from by ext; simp [or_comm],touched_union,← union_assoc]
    have hats := card_union_add_card_inter Z X
    have hZ : Z.card ≤ U.card + D.card + B.card := hs
    rw [he,card_insert_of_not_mem hn]
    by_cases hsel : X.card = 2 ∧ Disjoint X Z
    · have hTB : T ∉ B := fun hm => hn (hB hm)
      have hnew : ∀ R ∈ B, Disjoint X (touched G H {R}) := by
        intro R hr
        exact Disjoint.mono_right ((touched_mono_right
          (singleton_subset_iff.mpr (hB hr))).trans subset_union_right) hsel.2
      refine ⟨insert T B,insert_subset (mem_insert_self _ _) (hB.trans (subset_insert _ _)),
        ?_,?_,?_,?_⟩
      · rw [card_insert_of_not_mem hTB]; omega
      · intro R hr
        rcases mem_insert.mp hr with rfl|hr
        · exact hsel.1
        exact hc _ hr
      · intro R hr
        rcases mem_insert.mp hr with rfl|hr
        · exact Disjoint.mono_right subset_union_left hsel.2
        exact hdis _ hr
      · intro R hr L hl hne
        rcases mem_insert.mp hr with rfl|hr' <;> rcases mem_insert.mp hl with rfl|hl'
        · contradiction
        · exact hnew _ hl'
        · exact (hnew _ hr').symm
        exact hsep _ hr' _ hl' hne
    · refine ⟨B,hB.trans (subset_insert _ _),?_,hc,hdis,hsep⟩
      by_cases h2 : X.card = 2
      · have hh : ¬ Disjoint Z X := fun h => hsel ⟨h2,h.symm⟩
        have hh' := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hh)
        omega
      omega

structure RetainedDoubles (G : SimpleGraph V) (O A P B : Finset (Finset V)) : Prop where
  subset : B ⊆ P \ P.filter (TwoBlue G O)
  gain : t G O P ≤ sigma G O A P + B.card
  double : ∀ T ∈ B, (touched G O {T} ∩ touched G O A).card = 2
  fresh : ∀ R ∈ touched G O A, ∀ T ∈ P.filter (TwoBlue G O), ∀ L ∈ B,
    Meet G R T → ¬ Meet G R L
  sep : ∀ R ∈ touched G O A, ∀ T ∈ B, ∀ L ∈ B, Meet G R T → Meet G R L → T = L

theorem Optimal.retain_doubles (h : Optimal G O A P) :
    ∃ B, RetainedDoubles G O A P B := by
  let Q := P.filter (TwoBlue G O)
  let D := P \ Q
  let H := touched G O A
  let U := touched G H Q
  have hd : ∀ T ∈ D, (touched G H {T}).card ≤ 2 := by
    intro T ht
    have ht' : T ∈ P := sdiff_subset ht
    exact at_most_two h.outer (h.pack.1 _ ht') (Packing.avoids_member h.avoid ht')
  obtain ⟨B,hB,hs,hc,hdis,hsep⟩ := fresh_doubles U hd
  refine ⟨B,hB,?_,?_,?_,?_⟩
  · have he : U ∪ touched G H D = touched G H P := by
      unfold U D Q
      rw [←touched_union,union_sdiff_of_subset (filter_subset _ _)]
    have hi : H ⊆ H.filter (OneBlue G (A ∪ P)) ∪ touched G H P := by
      intro R hr
      by_cases hm : R ∈ touched G H P
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_filter.mpr ⟨hr,unhit_one h.outer hr hm⟩)
    have hj := (card_le_card hi).trans (card_union_le _ _)
    have hσ := sigma_exact h
    rw [he] at hs
    have he' : D.card = t G O P := card_sdiff (filter_subset _ _)
    rw [he'] at hs
    change _ ≤ cp G O A P + _ at hj
    change _ ≤ u G O A P + _ + _ at hs
    have hcard : H.card = A.card := h.outer.card_paired
    omega
  · intro T ht
    rw [← paired_contacts]
    exact hc _ ht
  · intro R hr T ht L hl hrt hrl
    exact disjoint_left.mp (hdis _ hl) (mem_touch_single.mpr ⟨hr,hrl⟩)
      (mem_touched_iff.mpr ⟨hr,T,ht,hrt⟩)
  · intro R hr T ht L hl hrt hrl
    by_contra hne
    exact disjoint_left.mp (hsep _ ht _ hl hne) (mem_touch_single.mpr ⟨hr,hrt⟩)
      (mem_touch_single.mpr ⟨hr,hrl⟩)

end Tuza
