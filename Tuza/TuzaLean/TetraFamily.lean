import TuzaLean.PrivateFaces

/-!
# Replacing faces simultaneously

The retained packing `B` includes the outer pages; the selected tetrahedra
occupy mutually disjoint edge sets outside `B`. One arbitrary face of each
tetrahedron gives the same increment in packing size and source count.
-/

noncomputable section
namespace Tuza
open scoped Classical

variable {V : Type*}

/-- The fixed part of the packing and the disjoint private tetrahedra. -/
structure TetraFamily (G : SimpleGraph V) (O A B : Finset (Finset V)) (I : Type*) where
  outer : Outer G O A
  retained : Packing G B
  pages : A ⊆ B
  block : I → Tetra G O
  separate : ∀ {i j}, i ≠ j → Disjoint (block i).domain (block j).domain
  avoid : ∀ i, Disjoint (block i).domain (edges G B)

namespace TetraFamily
variable {G : SimpleGraph V} {O A B : Finset (Finset V)} {I : Type*}
    (F : TetraFamily G O A B I)

def pick (s : I × Bool → Bool) (i : I) : Finset V :=
  (F.block i).face (s (i,false)) (s (i,true))

theorem pick_clique (s : I × Bool → Bool) (i : I) : G.IsNClique 3 (F.pick s i) :=
  (F.block i).face_clique _ _

theorem pick_mem (s : I × Bool → Bool) (i : I) :
    triangleEdges G (F.pick s i) ⊆ (F.block i).domain := (F.block i).face_mem _ _

theorem pick_source (s : I × Bool → Bool) (i : I) : TwoBlue G O (F.pick s i) :=
  (F.block i).face_source _ _

variable [Fintype I]

def chosen (s : I × Bool → Bool) : Finset (Finset V) := Finset.univ.image (F.pick s)

def outcome (s : I × Bool → Bool) : Finset (Finset V) := B ∪ F.chosen s

@[simp] theorem mem_chosen {s : I × Bool → Bool} {T : Finset V} :
    T ∈ F.chosen s ↔ ∃ i, F.pick s i = T := by simp [chosen]

theorem pick_in (s : I × Bool → Bool) (i : I) : F.pick s i ∈ F.outcome s :=
  Finset.mem_union.mpr (.inr ((F.mem_chosen).mpr ⟨i,rfl⟩))

omit [Fintype I] in
theorem injective (s : I × Bool → Bool) : Function.Injective (F.pick s) := by
  intro i j h
  by_contra hn
  obtain ⟨e,he⟩ := triangleEdges_nonempty (F.pick_clique s i)
  exact Finset.disjoint_left.mp (F.separate hn) (F.pick_mem s i he)
    (F.pick_mem s j (by rw [← h]; exact he))

theorem chosen_size (s : I × Bool → Bool) : (F.chosen s).card = Fintype.card I := by
  rw [chosen, Finset.card_image_of_injective _ (F.injective s),Finset.card_univ]

theorem chosen_packing (s : I × Bool → Bool) : Packing G (F.chosen s) := by
  constructor
  · intro T ht
    obtain ⟨i,rfl⟩ := F.mem_chosen.mp ht
    exact F.pick_clique s i
  intro T ht U hu hne e he hs hf
  obtain ⟨i,rfl⟩ := F.mem_chosen.mp ht
  obtain ⟨j,rfl⟩ := F.mem_chosen.mp hu
  exact Finset.disjoint_left.mp (F.separate (show i ≠ j from fun h => hne (congrArg _ h)))
    (F.pick_mem s i (mem_triangleEdges.mpr ⟨he,hs⟩))
    (F.pick_mem s j (mem_triangleEdges.mpr ⟨he,hf⟩))

theorem chosen_avoids (s : I × Bool → Bool) : Disjoint (edges G B) (edges G (F.chosen s)) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨T,ht,he'⟩ := mem_edges.mp hf
  obtain ⟨i,rfl⟩ := F.mem_chosen.mp ht
  exact Finset.disjoint_left.mp (F.avoid i) (F.pick_mem s i he') he

theorem packing (s : I × Bool → Bool) : Packing G (F.outcome s) :=
  F.retained.union (F.chosen_packing s) (F.chosen_avoids s)

theorem size (s : I × Bool → Bool) : (F.outcome s).card = B.card + Fintype.card I := by
  rw [outcome,Finset.card_union_of_disjoint (F.retained.disjoint_of_edges (F.chosen_avoids s)),
    F.chosen_size]

theorem source_count (s : I × Bool → Bool) :
    ((F.outcome s).filter (TwoBlue G O)).card =
    (B.filter (TwoBlue G O)).card + Fintype.card I := by
  have h : (F.chosen s).filter (TwoBlue G O) = F.chosen s := by
    refine Finset.filter_eq_self.mpr ?_
    intro T ht
    obtain ⟨i,rfl⟩ := F.mem_chosen.mp ht
    exact F.pick_source s i
  rw [outcome,Finset.filter_union,h,
    Finset.card_union_of_disjoint (Disjoint.mono_left (Finset.filter_subset _ _)
      (F.retained.disjoint_of_edges (F.chosen_avoids s))), F.chosen_size]

/-- The packing is maximal in size among packings containing the pages
with at least the same number of one-red triangles. This follows from
lexicographic optimality, but only for one fixed pair O,A is needed here. -/
def Optimal (s : I × Bool → Bool) : Prop :=
  ∀ K : Finset (Finset V), A ⊆ K → Packing G K →
  ((F.outcome s).filter (TwoBlue G O)).card ≤ (K.filter (TwoBlue G O)).card →
  K.card ≤ (F.outcome s).card

variable {s : I × Bool → Bool} {T : Finset V}

theorem optimal_all (h : F.Optimal s) (t : I × Bool → Bool) : F.Optimal t := by
  intro K ha hk hc
  rw [F.size,← F.size s]
  apply h K ha hk
  rw [F.source_count,← F.source_count t]
  exact hc

theorem maximal (h : F.Optimal s) (hT : G.IsNClique 3 T) :
    ¬ Disjoint (triangleEdges G T) (edges G (F.outcome s)) := by
  intro hd
  have hp := (F.packing s).union (Packing.single hT) (by simpa using hd.symm)
  have hsub : F.outcome s ⊆ F.outcome s ∪ {T} := Finset.subset_union_left
  have ha : A ⊆ F.outcome s := F.pages.trans Finset.subset_union_left
  have hc := h _ (ha.trans hsub) hp (Finset.card_le_card (Finset.filter_subset_filter _ hsub))
  have hdis := (F.packing s).disjoint_of_edges (Q := {T}) (by simpa using hd.symm)
  rw [Finset.card_union_of_disjoint hdis, Finset.card_singleton] at hc
  omega

/-- Any triangle avoiding the retained packing must lie inside a single
tetrahedron. Otherwise choose all faces so as to miss it and insert it. -/
theorem blocked (h : F.Optimal s) (hT : G.IsNClique 3 T)
    (hd : Disjoint (triangleEdges G T) (edges G B)) :
    ∃ i, T ⊆ (F.block i).vertices := by
  by_contra! hn
  have hex (i : I) : ∃ a b, Disjoint (triangleEdges G T)
      (triangleEdges G ((F.block i).face a b)) := by
    by_contra! h'
    exact hn i ((F.block i).subset_of_blocks hT h')
  choose a b hab using hex
  let t (p : I × Bool) := if p.2 then b p.1 else a p.1
  apply F.maximal (F.optimal_all h t) hT
  rw [outcome,edges_union]
  refine Finset.disjoint_union_right.mpr ⟨hd, Finset.disjoint_left.mpr ?_⟩
  intro e he hf
  obtain ⟨U,hu,hf⟩ := mem_edges.mp hf
  obtain ⟨i,rfl⟩ := F.mem_chosen.mp hu
  exact Finset.disjoint_left.mp (hab i) he hf

theorem root_fixed (h : F.Optimal s) (ht : T ∈ O) :
    (triangleEdges G T ∩ edges G B).Nonempty := by
  by_contra hn
  have hd : Disjoint (triangleEdges G T) (edges G B) :=
    Finset.disjoint_left.mpr (fun e he hf => hn ⟨e,Finset.mem_inter.mpr ⟨he,hf⟩⟩)
  obtain ⟨i,hi⟩ := F.blocked h (F.outer.roots.1 _ ht) hd
  exact (F.block i).root_outside F.outer.roots ht hi

#print axioms packing
#print axioms optimal_all
#print axioms blocked
#print axioms root_fixed

end TetraFamily
end Tuza
