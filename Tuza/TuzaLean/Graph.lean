import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Graph-theoretic interface for the triangle packing and transversal numbers. -/

namespace Tuza

variable {V : Type*}

/-- An unordered edge with both endpoints in a specified set of vertices. -/
def Supports (T : Finset V) (e : Sym2 V) : Prop :=
  ∀ v ∈ e, v ∈ T

/-- A set of triangles, no two of which share an edge. -/
def Packing (G : SimpleGraph V) (P : Finset (Finset V)) : Prop :=
  (∀ T ∈ P, G.IsNClique 3 T) ∧
  ∀ T ∈ P, ∀ U ∈ P, T ≠ U → ∀ e ∈ G.edgeSet, Supports T e → ¬ Supports U e

/-- A set of graph edges meeting every triangle. -/
def Cover (G : SimpleGraph V) (C : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ C, e ∈ G.edgeSet) ∧
  ∀ T, G.IsNClique 3 T → ∃ e ∈ C, Supports T e

/-- The maximum triangle packing size, characterized by a witness and optimality. -/
def PackingNumber (G : SimpleGraph V) (k : ℕ) : Prop :=
  (∃ P, Packing G P ∧ P.card = k) ∧ ∀ P, Packing G P → P.card ≤ k

/-- The minimum triangle cover size, characterized by a witness and optimality. -/
def CoverNumber (G : SimpleGraph V) (tau : ℕ) : Prop :=
  (∃ C, Cover G C ∧ C.card = tau) ∧ ∀ C, Cover G C → tau ≤ C.card

/-- Choose a covering edge for each packed triangle. These choices are distinct. -/
theorem packing_card_le_cover_card {G : SimpleGraph V}
    {P : Finset (Finset V)} {C : Finset (Sym2 V)}
    (hp : Packing G P) (hc : Cover G C) : P.card ≤ C.card := by
  classical
  have hit (T : P) : ∃ e : C, Supports T.val e.val := by
    obtain ⟨e, he, hs⟩ := hc.2 T.val (hp.1 T.val T.property)
    exact ⟨⟨e, he⟩, hs⟩
  choose f hf using hit
  apply Finset.card_le_card_of_injective (f := f)
  intro T U heq
  apply Subtype.ext
  by_contra hn
  have hU : Supports U.val (f T).val := by rw [heq]; exact hf U
  exact hp.2 T.val T.property U.val U.property hn (f T).val
    (hc.1 (f T).val (f T).property) (hf T) hU

theorem packingNumber_le_coverNumber {G : SimpleGraph V} {k tau : ℕ}
    (hp : PackingNumber G k) (hc : CoverNumber G tau) : k ≤ tau := by
  obtain ⟨P, hP, rfl⟩ := hp.1
  obtain ⟨C, hC, rfl⟩ := hc.1
  exact packing_card_le_cover_card hP hC

noncomputable def triangleEdges (G : SimpleGraph V) (T : Finset V) : Finset (Sym2 V) := by
  classical
  exact T.sym2.filter (· ∈ G.edgeSet)

theorem mem_triangleEdges {G : SimpleGraph V} {T : Finset V} {e : Sym2 V} :
    e ∈ triangleEdges G T ↔ e ∈ G.edgeSet ∧ Supports T e := by
  classical
  simp only [triangleEdges, Finset.mem_filter, Finset.mem_sym2_iff, Supports, and_comm]

theorem triangleEdges_card_le_three {G : SimpleGraph V} {T : Finset V}
    (hT : G.IsNClique 3 T) : (triangleEdges G T).card ≤ 3 := by
  classical
  obtain ⟨a, b, c, _, _, _, rfl⟩ := SimpleGraph.is3Clique_iff.mp hT
  have hsmall : triangleEdges G {a, b, c} ⊆
      ({s(a, b), s(a, c), s(b, c)} : Finset (Sym2 V)) := by
    intro e
    refine Sym2.inductionOn e (fun v w he => ?_)
    obtain ⟨hedge, hs⟩ := mem_triangleEdges.mp he
    have hv := hs v (by simp [Sym2.mem_iff])
    have hw := hs w (by simp [Sym2.mem_iff])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first
      | exact False.elim (G.loopless _ (G.mem_edgeSet.mp hedge))
      | simp [Sym2.eq_iff]
  exact (Finset.card_le_card hsmall).trans
    (Finset.card_insert_le _ _ |>.trans
      (Nat.succ_le_succ (Finset.card_insert_le _ _ |>.trans
        (by simp))))

/-- Edges in an optimal packing meet all triangles, giving the elementary factor 3. -/
theorem coverNumber_le_three_mul_packingNumber {G : SimpleGraph V} {k tau : ℕ}
    (hp : PackingNumber G k) (hc : CoverNumber G tau) : tau ≤ 3 * k := by
  classical
  obtain ⟨P, hP, hcard⟩ := hp.1
  let C := P.biUnion (triangleEdges G)
  have hCover : Cover G C := by
    constructor
    · intro e he
      obtain ⟨T, _, hmem⟩ := Finset.mem_biUnion.mp he
      exact (mem_triangleEdges.mp hmem).1
    · intro T hT
      by_contra hn
      push_neg at hn
      have hcommon : ∀ U ∈ P, ∀ e ∈ G.edgeSet, Supports U e → ¬ Supports T e := by
        intro U hU e he hs hst
        exact hn e (Finset.mem_biUnion.mpr ⟨U, hU, mem_triangleEdges.mpr ⟨he, hs⟩⟩) hst
      have hnot : T ∉ P := by
        intro h
        obtain ⟨a, b, c, hab, _, _, heq⟩ := SimpleGraph.is3Clique_iff.mp hT
        have hs : Supports T s(a,b) := by rw [heq]; simp [Supports, Sym2.mem_iff, forall_eq_or_imp]
        exact hcommon T h s(a,b) (G.mem_edgeSet.mpr hab) hs hs
      have hP' : Packing G (insert T P) := by
        constructor
        · intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hU
          · exact hT
          · exact hP.1 U hU
        · intro U hU W hW hne e he hsu hsw
          rcases Finset.mem_insert.mp hU with rfl | huP
          · rcases Finset.mem_insert.mp hW with rfl | hW
            · exact hne rfl
            · exact hcommon W hW e he hsw hsu
          · rcases Finset.mem_insert.mp hW with rfl | hwP
            · exact hcommon U huP e he hsu hsw
            · exact hP.2 U huP W hwP hne e he hsu hsw
      have hk := hp.2 _ hP'
      rw [Finset.card_insert_of_not_mem hnot, hcard] at hk
      exact Nat.not_succ_le_self _ hk
  calc
    tau ≤ C.card := hc.2 C hCover
    _ ≤ P.card * 3 := Finset.card_biUnion_le_card_mul P _ 3
      (fun T hT => triangleEdges_card_le_three (hP.1 T hT))
    _ = 3 * k := by rw [hcard, Nat.mul_comm]

#print axioms packingNumber_le_coverNumber
#print axioms coverNumber_le_three_mul_packingNumber

end Tuza
