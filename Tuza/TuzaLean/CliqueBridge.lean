import TuzaLean.Parameters

/-! # Mathlib formulation of triangle packing and covering

A packing is a subfamily of the three-cliques, any two of which
intersect in at most one vertex. A cover is a subset of the edges
whose deletion leaves a triangle-free graph. The final equivalence
expresses any numerical bound entirely in terms of those witnesses.
-/

namespace Tuza

variable {V : Type*} {G : SimpleGraph V}

private theorem supports_pair_iff {T : Finset V} {x y : V} :
    Supports T s(x,y) ↔ x ∈ T ∧ y ∈ T := by
  simp [Supports, Sym2.mem_iff]

/-- The pairwise predicate here is the one used by mathlib's
edge-disjoint-triangles condition, restricted to the chosen family. -/
theorem packing_iff_cliques {P : Finset (Finset V)} :
    Packing G P ↔ (↑P : Set (Finset V)) ⊆ G.cliqueSet 3 ∧
      (↑P : Set (Finset V)).Pairwise (fun T U => (T ∩ U : Set V).Subsingleton) := by
  constructor
  · intro h
    refine ⟨fun T hT => h.1 T hT, ?_⟩
    intro T hT U hU hne x hx y hy
    by_contra hxy
    have hadj : G.Adj x y := (h.1 T hT).1 hx.1 hy.1 hxy
    exact h.2 T hT U hU hne s(x,y) (G.mem_edgeSet.mpr hadj)
      (supports_pair_iff.mpr ⟨hx.1,hy.1⟩) (supports_pair_iff.mpr ⟨hx.2,hy.2⟩)
  · rintro ⟨h,hp⟩
    refine ⟨fun _ hT => h hT, ?_⟩
    intro T hT U hU hne e
    refine Sym2.inductionOn e ?_
    intro x y he ht hu
    obtain ⟨hxt,hyt⟩ := supports_pair_iff.mp ht
    obtain ⟨hxu,hyu⟩ := supports_pair_iff.mp hu
    exact (G.mem_edgeSet.mp he).ne (hp hT hU hne ⟨hxt,hxu⟩ ⟨hyt,hyu⟩)

/-- Deleting the covering edges is equivalent to hitting each triangle. -/
theorem cover_iff_deleteEdges {C : Finset (Sym2 V)} :
    Cover G C ↔ (↑C : Set (Sym2 V)) ⊆ G.edgeSet ∧ (G.deleteEdges C).CliqueFree 3 := by
  constructor
  · intro h
    refine ⟨fun _ he => h.1 _ he, ?_⟩
    intro T ht
    have hT := SimpleGraph.IsNClique.mono (G.deleteEdges_le ↑C) ht
    obtain ⟨e,he,hs⟩ := h.2 _ hT
    revert he hs
    refine Sym2.inductionOn e ?_
    intro x y he hs
    obtain ⟨hx,hy⟩ := supports_pair_iff.mp hs
    have hne := (G.mem_edgeSet.mp (h.1 _ he)).ne
    exact (SimpleGraph.deleteEdges_adj.mp (ht.1 hx hy hne)).2 he
  · rintro ⟨h,hc⟩
    refine ⟨fun e he => h he, ?_⟩
    intro T ht
    by_contra hn
    apply hc T
    refine ⟨?_, ht.2⟩
    intro x hx y hy hne
    exact SimpleGraph.deleteEdges_adj.mpr ⟨ht.1 hx hy hne, fun he =>
      hn ⟨s(x,y),he,supports_pair_iff.mpr ⟨hx,hy⟩⟩⟩

/-- No optimization definitions occur on the right. Any witnesses with
the desired inequality suffice, and optimal witnesses always exist. -/
theorem bound_iff_clique_witnesses [Finite V] (G : SimpleGraph V) (a b : ℕ) :
    a * triangleCoverNumber G ≤ b * trianglePackingNumber G ↔
      ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
        (↑P : Set (Finset V)) ⊆ G.cliqueSet 3 ∧
        (↑P : Set (Finset V)).Pairwise (fun T U => (T ∩ U : Set V).Subsingleton) ∧
        (↑C : Set (Sym2 V)) ⊆ G.edgeSet ∧ (G.deleteEdges C).CliqueFree 3 ∧
        a * C.card ≤ b * P.card := by
  constructor
  · intro h
    obtain ⟨P,hP,hp⟩ := (trianglePackingNumber_spec G).1
    obtain ⟨C,hC,hc⟩ := (triangleCoverNumber_spec G).1
    obtain ⟨h₁,h₂⟩ := packing_iff_cliques.mp hP
    obtain ⟨h₃,h₄⟩ := cover_iff_deleteEdges.mp hC
    exact ⟨P,C,h₁,h₂,h₃,h₄,by rwa [hp,hc]⟩
  · rintro ⟨P,C,h₁,h₂,h₃,h₄,h⟩
    have hp := (trianglePackingNumber_spec G).2 P (packing_iff_cliques.mpr ⟨h₁,h₂⟩)
    have hc := (triangleCoverNumber_spec G).2 C (cover_iff_deleteEdges.mpr ⟨h₃,h₄⟩)
    exact (Nat.mul_le_mul_left a hc).trans (h.trans (Nat.mul_le_mul_left b hp))

#print axioms bound_iff_clique_witnesses
end Tuza
