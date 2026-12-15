import TuzaLean.InternalRules

/-!
# The rule budget for one greedy block (Vuong, Lemma 5.2)

After reserving nine units for the center, the rules must fit into eight
units per source. Keep three selected pages in a large block: their
outside rules cost at most twelve, and their inside rules cost at most
three. At degree two the saving instead comes from testing a unique
partner. All unselected pages can afford both gate rules.
-/

noncomputable section
namespace Tuza
open Finset Coloring
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {O A P S B : Finset (Finset V)}
  {e : Sym2 V}

theorem Optimal.select_block (h : Optimal G O A P) (e : Sym2 V)
    (hmax : ∀ f, (S.filter (fun q => f ∈ singleSides G O A P q)).card ≤ B.card)
    (hd : 2 ≤ B.card) :
    ∃ T ⊆ B, ∃ v n m, Rate G v m ∧ 2 ≤ n ∧
      (∀ q ∈ T, IsPrivateSource G O A P q → 3 ≤ n) ∧
      ((∀ f, (S.filter (fun q => f ∈ singleSides G O A P q)).card ≤ 2) ∨ 4 ≤ n) ∧
      8 * (B \ T).card + n * T.card + m + 9 ≤ 8 * B.card ∧
      ∀ χ W, Interior G O A P T e χ W → Hit G (v χ) W := by
  by_cases h2 : B.card = 2
  · obtain ⟨v,n,m,hv,hn,hp,hcost,hi⟩ := Interior.two h e h2
    refine ⟨B,Subset.rfl,v,n,m,hv,hn,hp,Or.inl (fun f => (hmax f).trans h2.le),?_,hi⟩
    have hc := card_sdiff_add_card_eq_card (Subset.refl B)
    rw [h2]
    omega
  obtain ⟨T,ht,h3⟩ := exists_subset_card_eq (show 3 ≤ B.card by omega)
  obtain ⟨v,hv,hi⟩ := Interior.three h e h3
  refine ⟨T,ht,v,4,3,hv,by decide,fun _ _ _ => by decide,Or.inr le_rfl,?_,hi⟩
  have hcard := card_sdiff_add_card_eq_card ht
  omega

theorem Optimal.block_rules (h : Optimal G O A P) (hs : S ⊆ singleSources G O A P)
    (he : B = S.filter (fun q => e ∈ singleSides G O A P q))
    (hmax : ∀ f, (S.filter (fun q => f ∈ singleSides G O A P q)).card ≤ B.card)
    (hd : 2 ≤ B.card) :
    ∃ r n, Rate G r n ∧ n + 9 ≤ 8*B.card ∧
      (∀ q ∈ B, ∀ χ W, OneNeed G O A P q χ W → Hit G (r χ) W) ∧
      ∀ q ∈ B, ∀ p ∈ S, ∀ f χ W, PairNeed G O A P f q p χ W → Hit G (r χ) W := by
  obtain ⟨T,ht,v,n,m,hv,hn,hp,hdeg,hcost,hi⟩ := h.select_block e hmax hd
  have hmem : ∀ q ∈ B, q ∈ S ∧ e ∈ singleSides G O A P q := by
    rw [he]
    exact fun _ hq => mem_filter.mp hq
  obtain ⟨u,hu,hu'⟩ := batch (G:=G) (B \ T) 8 (GateNeed G O) (by
    intro q hq
    have hQ := hs (hmem q (mem_sdiff.mp hq).1).1
    exact GateNeed.rate (mem_filter.mp (mem_filter.mp hQ).1).2)
  obtain ⟨w,hw,hw'⟩ := batch (G:=G) T n (SideNeed G O A P S e) (by
    intro q hq
    obtain ⟨hqS,hqe⟩ := hmem q (ht hq)
    exact SideNeed.rate h hqS (hs hqS) hqe hn (hp q hq) hdeg)
  refine ⟨_,_,(hu.union hw).union hv,hcost,?_,?_⟩
  · intro q hq χ W hc
    by_cases hq' : q ∈ T
    · exact (hw' q hq' χ W (Or.inl hc)).right.left
    · exact (hu' q (mem_sdiff.mpr ⟨hq,hq'⟩) χ W (hc.gate h)).left.left
  intro q hq p hpS f χ W hc
  by_cases hq' : q ∈ T
  · by_cases hf : f = e
    · subst f
      by_cases hp' : p ∈ T
      · exact (hi χ W ⟨q,hq',p,hp',hc⟩).right
      · have hpB : p ∈ B := by rw [he]; exact mem_filter.mpr ⟨hpS,hc.symm.side⟩
        exact (hu' p (mem_sdiff.mpr ⟨hpB,hp'⟩) χ W (hc.symm.gate h)).left.left
    · exact (hw' q hq' χ W (Or.inr ⟨p,hpS,f,hf,hc⟩)).right.left
  · exact (hu' q (mem_sdiff.mpr ⟨hq,hq'⟩) χ W (hc.gate h)).left.left

#print axioms Optimal.block_rules
end Tuza
