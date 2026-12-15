import TuzaLean.Exchange

/-! Attainment and uniqueness of both graph parameters on finite graphs. -/

namespace Tuza

variable {V : Type*}

theorem packingNumber_unique {G : SimpleGraph V} {k l : ℕ}
    (hk : PackingNumber G k) (hl : PackingNumber G l) : k = l := by
  obtain ⟨P, hP, rfl⟩ := hk.1
  obtain ⟨Q, hQ, rfl⟩ := hl.1
  exact le_antisymm (hl.2 P hP) (hk.2 Q hQ)

theorem coverNumber_unique {G : SimpleGraph V} {t u : ℕ}
    (ht : CoverNumber G t) (hu : CoverNumber G u) : t = u := by
  obtain ⟨C, hC, rfl⟩ := ht.1
  obtain ⟨D, hD, rfl⟩ := hu.1
  exact le_antisymm (ht.2 D hD) (hu.2 C hC)

theorem packingNumber_exists [Finite V] (G : SimpleGraph V) : ∃ k, PackingNumber G k := by
  classical
  letI := Fintype.ofFinite V
  let S := (Finset.univ : Finset (Finset (Finset V))).filter (Packing G)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Packing.empty G⟩⟩
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image S Finset.card hS
  exact ⟨P.card, ⟨P, (Finset.mem_filter.mp hP).2, rfl⟩,
    fun Q hQ => hmax Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)⟩

theorem coverNumber_exists [Finite V] (G : SimpleGraph V) : ∃ tau, CoverNumber G tau := by
  classical
  letI := Fintype.ofFinite V
  let S := (Finset.univ : Finset (Finset (Sym2 V))).filter (Cover G)
  let C := (Finset.univ : Finset (Sym2 V)).filter (· ∈ G.edgeSet)
  have hC : Cover G C := by
    constructor
    · intro e he
      exact (Finset.mem_filter.mp he).2
    · intro T hT
      obtain ⟨e, he⟩ := triangleEdges_nonempty hT
      obtain ⟨hg, hs⟩ := mem_triangleEdges.mp he
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩, hs⟩
  have hS : S.Nonempty := ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩⟩
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image S Finset.card hS
  exact ⟨D.card, ⟨D, (Finset.mem_filter.mp hD).2, rfl⟩,
    fun Q hQ => hmin Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)⟩

noncomputable def trianglePackingNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  (packingNumber_exists G).choose

noncomputable def triangleCoverNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  (coverNumber_exists G).choose

theorem trianglePackingNumber_spec [Finite V] (G : SimpleGraph V) :
    PackingNumber G (trianglePackingNumber G) := (packingNumber_exists G).choose_spec

theorem triangleCoverNumber_spec [Finite V] (G : SimpleGraph V) :
    CoverNumber G (triangleCoverNumber G) := (coverNumber_exists G).choose_spec

#print axioms trianglePackingNumber_spec
#print axioms triangleCoverNumber_spec

end Tuza
