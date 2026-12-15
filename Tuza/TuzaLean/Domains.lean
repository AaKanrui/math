import TuzaLean.Centres
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Independent regional domains and exact budget identity -/

noncomputable section
namespace Tuza
open scoped Classical BigOperators

variable {V : Type*} {G : SimpleGraph V} {T R U W : Finset V}
  {O A B C P Q S : Finset (Finset V)} {e : Sym2 V} {m : ℕ}

def domain (G : SimpleGraph V) (O A : Finset (Finset V)) (T : Finset V) : Finset (Sym2 V) :=
  triangleEdges G T ∪ (touched G O {T}).biUnion (pageDomain G A)

def rankOf (G : SimpleGraph V) (O : Finset (Finset V)) (T : Finset V) : ℕ :=
  (touched G O {T}).card

def budget (G : SimpleGraph V) (O A C : Finset (Finset V)) (T : Finset V) : ℕ :=
  if T ∈ C then 2 * rankOf G O T else if T ∈ touched G O A then 2 else 3

theorem domain_root (h : Outer G O A) (hr : R ∈ O) :
    domain G O A R = pageDomain G A R := by
  unfold domain
  rw [touched_single_in h.roots hr, Finset.singleton_biUnion]
  exact Finset.union_eq_right.mpr Finset.subset_union_left

theorem domain_unpaired (hr : R ∈ O) (hn : R ∉ touched G O A) :
    pageDomain G A R = triangleEdges G R := by
  have he : touched G A {R} = ∅ := by
    refine Finset.not_nonempty_iff_eq_empty.mp ?_
    rintro ⟨T,ht⟩
    obtain ⟨ht,hm⟩ := mem_touch_single.mp ht
    exact hn (mem_touched_iff.mpr ⟨hr,T,ht,hm.symm⟩)
  simp [pageDomain,he]

theorem domain_paired (h : Outer G O A) (hr : R ∈ touched G O A) :
    ∃ T ∈ A, Meet G R T ∧ T ≠ R ∧
      pageDomain G A R = triangleEdges G R ∪ triangleEdges G T := by
  obtain ⟨ho,T,ht,hm⟩ := mem_touched_iff.mp hr
  have he : touched G A {R} = {T} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_touch_single.mpr ⟨ht,hm.symm⟩,?_⟩
    intro U hu
    obtain ⟨ha,hn⟩ := mem_touch_single.mp hu
    exact h.page_unique ho ha ht hn.symm hm
  exact ⟨T,ht,hm,by rintro rfl; exact (h.blue T ht).ne_root h.roots ho,
    by rw [pageDomain,he,edges_singleton]⟩

theorem Centres.disjoint_domains (hc : Centres G O A C m) (h : Outer G O A)
    (ht : T ∈ leaders G O C) (hu : U ∈ leaders G O C) (hn : T ≠ U) :
    Disjoint (domain G O A T) (domain G O A U) := by
  have hP := (hc.partition h).1
  have sep (T U : Finset V) (ht : T ∈ leaders G O C) (hu : U ∈ leaders G O C) (hn : T ≠ U) :
      Disjoint (triangleEdges G T) ((touched G O {U}).biUnion (pageDomain G A)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    obtain ⟨R,hr,hf⟩ := Finset.mem_biUnion.mp hf
    have ho := touched_subset hr
    have hne : R ∉ touched G O {T} := fun hx => Finset.disjoint_left.mp (hP ht hu hn) hx hr
    rcases Finset.mem_union.mp hf with hf|hf
    · exact hne (mem_touch_single.mpr ⟨ho,meet_iff.mpr ⟨e,hf,he⟩⟩)
    obtain ⟨J,hj,he'⟩ := mem_edges.mp hf
    obtain ⟨ha,hjm⟩ := mem_touch_single.mp hj
    have hm : Meet G T J := meet_iff.mpr ⟨e,he,he'⟩
    by_cases hcen : T ∈ C
    · exact Packing.nonmeeting hc.disj ha hcen hm.symm
    have hrt := (leaders_root ht hcen).1
    have heq := (h.blue _ ha).unique h.roots ho hrt hjm.symm hm
    rw [touched_single_in h.roots hrt] at hne
    exact hne (Finset.mem_singleton.mpr heq)
  unfold domain
  refine Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_right.mpr ⟨(hc.leaders_pack h).edges_disjoint ht hu hn,sep T U ht hu hn⟩,
      Finset.disjoint_union_right.mpr ⟨(sep U T hu ht hn.symm).symm, ?_⟩⟩
  refine Finset.disjoint_left.mpr ?_
  intro e he hf
  obtain ⟨R,hr,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨W,hw,hf⟩ := Finset.mem_biUnion.mp hf
  have hdiff : R ≠ W := by
    rintro rfl
    exact Finset.disjoint_left.mp (hP ht hu hn) hr hw
  exact Finset.disjoint_left.mp (pageDomains_disjoint h.roots h.pages h.blue
    (touched_subset hr) (touched_subset hw) hdiff) he hf

theorem Centres.sum_rank (hc : Centres G O A C m) (h : Outer G O A) :
    (∑ T ∈ leaders G O C,rankOf G O T) = O.card := by
  unfold rankOf
  rw [← Finset.card_biUnion (hc.partition h).1,(hc.partition h).2]

theorem Centres.sum_paired (hc : Centres G O A C m) (h : Outer G O A) :
    (∑ T ∈ leaders G O C, (touched G O {T} ∩ touched G O A).card) = A.card := by
  have hp := hc.partition h
  have hs : (↑(leaders G O C) : Set (Finset V)).PairwiseDisjoint
      (fun T => touched G O {T} ∩ touched G O A) := by
    intro T ht U hu hn
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hp.1 ht hu hn)
  have he : (leaders G O C).biUnion (fun T => touched G O {T} ∩ touched G O A) =
      touched G O A := by
    ext R
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨T,_,hr⟩
      exact (Finset.mem_inter.mp hr).2
    intro hr
    have ho : R ∈ (leaders G O C).biUnion (fun T => touched G O {T}) := by
      rw [hp.2]; exact touched_subset hr
    obtain ⟨T,ht,hm⟩ := Finset.mem_biUnion.mp ho
    exact ⟨T,ht,Finset.mem_inter.mpr ⟨hm,hr⟩⟩
  rw [← Finset.card_biUnion hs, he,h.card_paired]

/-- In a region with r roots the savings are the number of paired roots
plus a further unit if the region has a chosen centre. -/
theorem Centres.budget_eq (hc : Centres G O A C m) (h : Outer G O A)
    (ht : T ∈ leaders G O C) :
    budget G O A C T + (touched G O {T} ∩ touched G O A).card +
      (if T ∈ C then 1 else 0) = 3 * rankOf G O T := by
  unfold budget rankOf
  by_cases hc' : T ∈ C
  · rw [if_pos hc',if_pos hc']
    have he := Finset.card_sdiff_add_card_inter (touched G O {T}) (touched G O A)
    rw [hc.depth T hc'] at he
    omega
  rw [if_neg hc',if_neg hc',touched_single_in h.roots (leaders_root ht hc').1]
  by_cases hp : T ∈ touched G O A <;> simp [hp]

theorem Centres.sum_budget (hc : Centres G O A C m) (h : Outer G O A) :
    (∑ T ∈ leaders G O C,budget G O A C T) + A.card + C.card = 3 * O.card := by
  have hs := Finset.sum_congr (Finset.Subset.antisymm (Finset.Subset.refl (leaders G O C))
    (Finset.Subset.refl (leaders G O C))) (fun T ht => hc.budget_eq h ht)
  have hsub : C ⊆ leaders G O C := Finset.subset_union_left
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib, hc.sum_paired h, ← Finset.mul_sum,
    hc.sum_rank h,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hsub] at hs
  simpa using hs

#print axioms Centres.disjoint_domains
#print axioms Centres.sum_budget

end Tuza
