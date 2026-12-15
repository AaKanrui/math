import TuzaLean.FreePages

/-! Cardinality of the candidate page cover in Vuong's Lemma 6.1.
This file does not assert that the candidate covers every triangle. -/
noncomputable section
namespace Tuza
open scoped Classical BigOperators
variable {V : Type*} {G : SimpleGraph V} {O A P S H B L : Finset (Finset V)}
  {J : Finset (Sym2 V)}

def sourceGates (G : SimpleGraph V) (O : Finset (Finset V)) (R : Finset (Finset V)) :
    Finset (Sym2 V) := R.biUnion (bluePart G O)

theorem gates_graph (R : Finset (Finset V)) {e : Sym2 V} (he : e ∈ sourceGates G O R) :
    e ∈ G.edgeSet := by
  obtain ⟨T,_,ht⟩ := Finset.mem_biUnion.mp he
  exact (mem_triangleEdges.mp (Finset.mem_inter.mp ht).1).1

theorem gates_card (hP : Packing G P) (hR : B ⊆ P.filter (TwoBlue G O)) :
    (sourceGates G O B).card = 2 * B.card := by
  have hpack := hP.of_subset (hR.trans (Finset.filter_subset _ _))
  have hEq : sourceGates G O B = edges G B ∩ edges G O := by
    unfold sourceGates edges bluePart
    rw [Finset.biUnion_inter]
    rfl
  rw [hEq,hpack.edgeIntersectionCard]
  calc
    _ = ∑ T ∈ B, (2 : ℕ) := Finset.sum_congr rfl (fun T ht => (Finset.mem_filter.mp (hR ht)).2)
    _ = _ := by simp [Nat.mul_comm]

theorem Packing.card_edges_exact {R : Finset (Finset V)} (hR : Packing G R) :
    (edges G R).card = 3 * R.card := by
  unfold edges
  rw [Finset.card_biUnion]
  · simpa [triangleEdges_card_eq_three,Nat.mul_comm] using
      (Finset.sum_congr rfl (fun T ht => triangleEdges_card_eq_three (hR.1 T ht)) :
        ∑ T ∈ R, (triangleEdges G T).card = ∑ T ∈ R, (3 : ℕ))
  · exact fun T ht W hw hne => hR.edges_disjoint ht hw hne

def pageCandidateCore (G : SimpleGraph V) (O A P S H : Finset (Finset V))
    (J : Finset (Sym2 V)) : Finset (Sym2 V) :=
  (edges G (A ∪ P) \ sourceGates G O (S ∪ H)) ∪ J

def pageCandidate (G : SimpleGraph V) (O A P S H : Finset (Finset V))
    (J : Finset (Sym2 V)) (B L : Finset (Finset V)) : Finset (Sym2 V) :=
  pageCandidateCore G O A P S H J ∪ sourceGates G O (B ∪ L)

/-- A source already hit by the core requires at most one additional gate.
One representative of each disjoint reciprocal pair requires at most two.
Under the indicated cardinal partition these add at most h edges in total. -/
theorem pageCandidate_patching_cost
    (hH : H ⊆ P.filter (TwoBlue G O)) (hB : B ⊆ H) (hL : L ⊆ H)
    (hbudget : B.card + 2 * L.card ≤ H.card)
    (hhit : ∀ T ∈ B, ∃ e ∈ bluePart G O T, e ∈ pageCandidateCore G O A P S H J) :
    (sourceGates G O (B ∪ L) \ pageCandidateCore G O A P S H J).card ≤ H.card := by
  let C := pageCandidateCore G O A P S H J
  have hd :
      (sourceGates G O (B ∪ L) \ C) =
        (B ∪ L).biUnion (fun T => bluePart G O T \ C) := by
    ext e
    simp only [sourceGates,Finset.mem_sdiff,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨T,hT,he⟩,hn⟩
      exact ⟨T,hT,he,hn⟩
    · rintro ⟨T,hT,he,hn⟩
      exact ⟨⟨T,hT,he⟩,hn⟩
  have h₁ : (B.biUnion (fun T => bluePart G O T \ C)).card ≤ B.card := by
    have hs := Finset.card_biUnion_le_card_mul B (fun T => bluePart G O T \ C) 1
      (fun T ht => by
        change (bluePart G O T \ C).card ≤ 1
        obtain ⟨e,he,hC⟩ := hhit T ht
        have hn : e ∉ bluePart G O T \ C := fun h => (Finset.mem_sdiff.mp h).2 hC
        have hu : insert e (bluePart G O T \ C) ⊆ bluePart G O T :=
          Finset.insert_subset he Finset.sdiff_subset
        have hcard := Finset.card_le_card hu
        have hb := (Finset.mem_filter.mp (hH (hB ht))).2
        change (bluePart G O T).card = 2 at hb
        rw [Finset.card_insert_of_not_mem hn,hb] at hcard
        omega)
    simpa using hs
  have h₂ : (L.biUnion (fun T => bluePart G O T \ C)).card ≤ L.card * 2 := by
    apply Finset.card_biUnion_le_card_mul
    intro T ht
    have hb := (Finset.mem_filter.mp (hH (hL ht))).2
    change (bluePart G O T).card = 2 at hb
    rw [←hb]
    exact Finset.card_le_card Finset.sdiff_subset
  have hu :
      (B ∪ L).biUnion (fun T => bluePart G O T \ C) =
        B.biUnion (fun T => bluePart G O T \ C) ∪ L.biUnion (fun T => bluePart G O T \ C) := by
    ext e
    simp only [Finset.mem_biUnion,Finset.mem_union]
    aesop
  rw [hd,hu]
  have hc := Finset.card_union_le (B.biUnion fun T => bluePart G O T \ C)
    (L.biUnion fun T => bluePart G O T \ C)
  omega

/-- With the graph-realized occupied edge count, deleting all gates from
singleton and repeated sources saves exactly two per source. Hinge additions
and cycle-breaking patches restore no more than λ−b+j and h edges. -/
theorem Optimal.pageCandidate_budget (h : Optimal G O A P)
    (hS : S ⊆ P.filter (TwoBlue G O)) (hH : H ⊆ P.filter (TwoBlue G O))
    (hSH : Disjoint S H) {b j : ℕ}
    (hinge_count : J.card + b ≤ S.card + j)
    (hB : B ⊆ H) (hL : L ⊆ H) (hbudget : B.card + 2 * L.card ≤ H.card)
    (hhit : ∀ T ∈ B, ∃ e ∈ bluePart G O T, e ∈ pageCandidateCore G O A P S H J) :
    (pageCandidate G O A P S H J B L).card + S.card + H.card + b ≤
      3 * (A.card + P.card) + j := by
  have hSH' : S ∪ H ⊆ P.filter (TwoBlue G O) := Finset.union_subset hS hH
  have hG : sourceGates G O (S ∪ H) ⊆ edges G (A ∪ P) := by
    intro e he
    obtain ⟨T,hT,hEt⟩ := Finset.mem_biUnion.mp he
    exact mem_edges.mpr ⟨T,Finset.mem_union_right _ (Finset.mem_filter.mp (hSH' hT)).1,
      (Finset.mem_inter.mp hEt).1⟩
  have hgate := gates_card h.pack hSH'
  rw [Finset.card_union_of_disjoint hSH] at hgate
  have hK := h.combined.card_edges_exact
  rw [h.parameters.1] at hK
  have hGK := Finset.card_le_card hG
  have hC := Finset.card_union_le (edges G (A ∪ P) \ sourceGates G O (S ∪ H)) J
  rw [Finset.card_sdiff hG] at hC
  change (pageCandidateCore G O A P S H J).card ≤ _ at hC
  have hp := pageCandidate_patching_cost hH hB hL hbudget hhit
  have hsplit :
      pageCandidate G O A P S H J B L = pageCandidateCore G O A P S H J ∪
        (sourceGates G O (B ∪ L) \ pageCandidateCore G O A P S H J) := by
    unfold pageCandidate
    ext e
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  rw [hsplit]
  have hsize := Finset.card_union_le (pageCandidateCore G O A P S H J)
    (sourceGates G O (B ∪ L) \ pageCandidateCore G O A P S H J)
  omega

#print axioms Optimal.pageCandidate_budget
end Tuza

