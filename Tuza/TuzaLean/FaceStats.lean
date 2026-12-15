import TuzaLean.ScoreOptimal

/-!
# Counting the paired and unpaired roots

We use natural numbers for all graph counts. Before casting a difference
to the reals, prove that the subtraction is exact. In particular the
definition of σ uses the paired-root occupancy estimate proved below.
-/

noncomputable section
namespace Tuza.FaceStats
open scoped Classical BigOperators

variable {V : Type*}

def u (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  (touched G (touched G O A) (P.filter (TwoBlue G O))).card

def cp (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  ((touched G O A).filter (OneBlue G (A ∪ P))).card

def cu (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  (O.filter fun T => T ∉ touched G O A ∧ OneBlue G (A ∪ P) T).card

def c₃ (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  (O.filter (ThreeBlue G (A ∪ P))).card

def v (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  (privateLinks G O A (A ∪ P)).card

def t (G : SimpleGraph V) (O P : Finset (Finset V)) :=
  P.card - (P.filter (TwoBlue G O)).card

def sigma (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  cp G O A P + u G O A P + 2 * t G O P - A.card

def alpha (G : SimpleGraph V) (O A P : Finset (Finset V)) (tau : ℕ) :=
  3 * O.card - (tau + A.card + u G O A P)

variable {G : SimpleGraph V} {O A P Q : Finset (Finset V)} {R T : Finset V}

theorem paired_split (G : SimpleGraph V) (O A P : Finset (Finset V)) :
    cp G O A P + cu G O A P = (O.filter (OneBlue G (A ∪ P))).card := by
  let C := O.filter (OneBlue G (A ∪ P))
  let B := touched G O A
  have h1 : (touched G O A).filter (OneBlue G (A ∪ P)) = C.filter (· ∈ B) := by
    ext R
    simp only [C,B,Finset.mem_filter]
    exact ⟨fun ⟨hr,hb⟩ => ⟨⟨touched_subset hr,hb⟩,hr⟩,
      fun ⟨⟨_,hb⟩,hr⟩ => ⟨hr,hb⟩⟩
  have h2 : (O.filter fun T => T ∉ touched G O A ∧ OneBlue G (A ∪ P) T) =
      C.filter (fun R => R ∉ B) := by
    ext R
    simp only [C,B,Finset.mem_filter]
    tauto
  unfold cp cu
  rw [h1,h2]
  exact Finset.filter_card_add_filter_neg_card_eq_card _

/-- An outer page meets a given paired root in the only occupied
edge of A there: two different pages cannot use the same root. -/
theorem outer_spine (h : Outer G O A) (hr : R ∈ touched G O A) :
    OneBlue G A R := by
  obtain ⟨ho,T,ht,hm⟩ := mem_touched_iff.mp hr
  have hsub : triangleEdges G R ∩ edges G A ⊆ triangleEdges G T ∩ edges G O := by
    intro e he
    obtain ⟨he,hf⟩ := Finset.mem_inter.mp he
    obtain ⟨U,hu,hg⟩ := mem_edges.mp hf
    have hh := h.page_unique ho ht hu hm (meet_iff.mpr ⟨e,he,hg⟩)
    subst U
    exact Finset.mem_inter.mpr ⟨hg,mem_edges.mpr ⟨_,ho,he⟩⟩
  obtain ⟨e,he,hf⟩ := meet_iff.mp hm
  exact le_antisymm ((Finset.card_le_card hsub).trans (h.blue _ ht).le)
    (Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he,mem_edges.mpr ⟨_,ht,hf⟩⟩⟩)

theorem unhit_one (h : Outer G O A) (hr : R ∈ touched G O A)
    (hn : R ∉ touched G (touched G O A) P) : OneBlue G (A ∪ P) R := by
  have hd : Disjoint (triangleEdges G R) (edges G P) :=
    not_not.mp (fun hh => hn (mem_touched.mpr ⟨hr,hh⟩))
  unfold OneBlue
  rw [edges_union,Finset.inter_union_distrib_left,Finset.disjoint_iff_inter_eq_empty.mp hd,
    Finset.union_empty]
  exact outer_spine h hr

theorem at_most_two (h : Outer G O A) (hT : G.IsNClique 3 T)
    (hd : Disjoint (edges G A) (triangleEdges G T)) :
    (touched G (touched G O A) {T}).card ≤ 2 := by
  have he : touched G (touched G O A) {T} = touched G O {T} ∩ touched G O A := by
    ext R
    simp only [mem_touch_single,Finset.mem_inter]
    exact ⟨fun ⟨hr,hm⟩ => ⟨⟨touched_subset hr,hm⟩,hr⟩,fun ⟨⟨_,hm⟩,hr⟩ => ⟨hr,hm⟩⟩
  rw [he]
  have hle := (touched_le_blue h.roots (T := T)).trans
    ((Finset.card_le_card Finset.inter_subset_left).trans (triangleEdges_card_le_three hT))
  have hlo := h.unpaired_hall (Packing.single hT) (by simpa using hd)
  rw [Finset.card_singleton] at hlo
  have hx := Finset.card_sdiff_add_card_inter (touched G O {T}) (touched G O A)
  omega

theorem touches_bound (h : Outer G O A) (hpack : Packing G Q)
    (hd : Disjoint (edges G A) (edges G Q)) :
    (touched G (touched G O A) Q).card ≤ 2 * Q.card := by
  have he : touched G (touched G O A) Q =
      Q.biUnion (fun T => touched G (touched G O A) {T}) := by
    ext R
    simp only [mem_touched_iff,Finset.mem_biUnion,Finset.mem_singleton,exists_eq_left]
    exact ⟨fun ⟨hr,T,ht,hm⟩ => ⟨T,ht,hr,hm⟩,fun ⟨T,ht,hr,hm⟩ => ⟨hr,T,ht,hm⟩⟩
  rw [he,Nat.mul_comm]
  apply Finset.card_biUnion_le_card_mul
  intro T ht
  exact at_most_two h (hpack.1 T ht) (Finset.disjoint_left.mpr fun e he hf =>
    Finset.disjoint_left.mp hd he (mem_edges.mpr ⟨_,ht,hf⟩))

/-- This is the untruncated content of σ ≥ 0, baseline (1). -/
theorem sigma_lower (h : Optimal G O A P) :
    A.card ≤ cp G O A P + u G O A P + 2 * t G O P := by
  let Q := P.filter (TwoBlue G O)
  have hq : Q ⊆ P := Finset.filter_subset _ _
  let C := (touched G O A).filter (OneBlue G (A ∪ P))
  let X := touched G (touched G O A) Q
  let Y := touched G (touched G O A) (P \ Q)
  have hsub : touched G O A ⊆ C ∪ X ∪ Y := by
    intro R hr
    by_cases hn : R ∈ touched G (touched G O A) P
    · have heq : touched G (touched G O A) P = X ∪ Y := by
        rw [← touched_union, Finset.union_sdiff_of_subset hq]
      rw [heq] at hn
      rcases Finset.mem_union.mp hn with hx|hy
      · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hx)))
      exact Finset.mem_union.mpr (.inr hy)
    exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr
      (.inl (Finset.mem_filter.mpr ⟨hr,unhit_one h.outer hr hn⟩))))
  have hY : Y.card ≤ 2 * t G O P := by
    have h' := touches_bound h.outer (h.pack.of_subset (Finset.sdiff_subset (t := Q)))
      (Disjoint.mono_right (edges_mono Finset.sdiff_subset) h.avoid)
    rw [Finset.card_sdiff hq] at h'
    exact h'
  rw [← h.outer.card_paired]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le C X) hY))

theorem sigma_exact (h : Optimal G O A P) :
    sigma G O A P + A.card = cp G O A P + u G O A P + 2 * t G O P :=
  Nat.sub_add_cancel (sigma_lower h)

#print axioms paired_split
#print axioms sigma_exact
end Tuza.FaceStats
