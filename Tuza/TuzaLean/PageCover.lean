import TuzaLean.PageHinges
import TuzaLean.PageMissed
import TuzaLean.Reciprocal

/-!
# The page-switch cover

The initial patches cost at most one edge each. The as-yet unpatched
reciprocal pairs form a matching, so one additional patch per pair can
cost two edges. Together with the distinct opposite-edge estimate this
accounts for the full cover.
-/

noncomputable section
namespace Tuza
open Finset FaceStats
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P : Finset (Finset V)}
  {gs : List (Sym2 V × Finset (Finset V))} {tau : ℕ}

theorem Optimal.page_cover (h : Optimal G O A P) (ht : CoverNumber G tau)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs) :
    tau + (singles G O A P gs).card + (repeatedSources G O A P).card +
      (privateSingles G O A P gs).card ≤
      3 * (A.card + P.card) + (privateHinges G O A P gs).card := by
  by_cases hv : Nonempty V
  · obtain ⟨v⟩ := hv
    obtain ⟨F⟩ := PagePlan.exists_plan v h
      (show singles G O A P gs ⊆ singleSources G O A P from filter_subset _ _)
      (Subset.refl (repeatedSources G O A P))
    have hB : F.initialPatch ⊆ repeatedSources G O A P := filter_subset _ _
    obtain ⟨L,_,hsize,hrep⟩ := h.patch_reciprocal
      (F.hs.trans (filter_subset _ _)) (F.hh.trans (filter_subset _ _))
      F.single_repeated_disjoint (F.opposite_bound h) hB
      (fun _ hq => (mem_filter.mp hq).2) F.reciprocal
      (fun _ _ _ _ hh => F.reciprocal_symm hh) (fun _ _ => F.reciprocal_irr)
      (fun _ _ _ hj _ hk => F.reciprocal_unique h
        (mem_union_right _ (mem_sdiff.mp hj).1) (mem_union_right _ (mem_sdiff.mp hk).1))
    have hcov := F.candidate_covers h hrep (fun _ hq _ hu hn =>
      hg.singleton_disjoint ((mem_singles hg).mp hq) ((mem_singles hg).mp hu) hn)
    have := ht.2 _ hcov
    omega
  · have hempty : Cover G ∅ := by
      refine ⟨by simp,fun T ht => ?_⟩
      obtain ⟨a,_⟩ := SimpleGraph.is3Clique_iff.mp ht
      exact (hv ⟨a⟩).elim
    have hp : P = ∅ := by
      ext T
      simp only [not_mem_empty,iff_false]
      intro hT
      obtain ⟨a,_⟩ := SimpleGraph.is3Clique_iff.mp (h.pack.1 T hT)
      exact hv ⟨a⟩
    have ht0 := ht.2 _ hempty
    simp only [card_empty,nonpos_iff_eq_zero] at ht0
    simp [ht0,hp,singles,privateSingles,singleSources,repeatedSources]

#print axioms Optimal.page_cover
end Tuza
