import TuzaLean.PairRules

/-!
# Summing the local rules in greedy order

A contact between two sources is handled at the first block containing
either one. If that first block were a singleton, both surviving sources
would still have their common side, contradicting the maximality rule.
Singleton one-source needs are postponed; this lets the private hinge
rule pay once per *distinct* hinge rather than once per singleton.
-/

noncomputable section
namespace Tuza
open Finset Coloring FaceStats
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {O A P S L : Finset (Finset V)}
  {gs : List (Sym2 V × Finset (Finset V))}

def BlockSelector (G : SimpleGraph V) (O A P : Finset (Finset V)) : Prop :=
  ∀ {S B : Finset (Finset V)} {e : Sym2 V},
    S ⊆ singleSources G O A P →
    B = S.filter (fun q => e ∈ singleSides G O A P q) →
    (∀ f, (S.filter (fun q => f ∈ singleSides G O A P q)).card ≤ B.card) →
    2 ≤ B.card →
    ∃ r n, Rate G r n ∧ n + 9 ≤ 8 * B.card ∧
      (∀ q ∈ B, ∀ χ W, OneNeed G O A P q χ W → Hit G (r χ) W) ∧
      ∀ q ∈ B, ∀ p ∈ S, ∀ f χ W, PairNeed G O A P f q p χ W → Hit G (r χ) W

theorem GreedyGrouping.select_groups (hg : GreedyGrouping (singleSides G O A P) S gs)
    (block : BlockSelector G O A P) (hs : S ⊆ singleSources G O A P)
    (hl : ∀ e q, (e,{q}) ∈ gs → q ∈ L) :
    ∃ r n, Rate G r n ∧ n + 9 * gs.length ≤ 8 * S.card + (S ∩ L).card ∧
      (∀ q ∈ S, q ∉ L → ∀ χ W, OneNeed G O A P q χ W → Hit G (r χ) W) ∧
      ∀ q ∈ S, ∀ p ∈ S, ∀ f χ W, PairNeed G O A P f q p χ W → Hit G (r χ) W := by
  induction hg with
  | nil => exact ⟨_,_,Rate.empty _, by simp⟩
  | @cons S e gs hne hmax htail ih =>
    -- GreedyGrouping is polymorphic and uses classical equality on sources
    -- and sides. Align it with the concrete Finset and Sym2 instances.
    have eV : (fun a b : Finset V => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Finset V)) := Subsingleton.elim _ _
    have eE : (fun a b : Sym2 V => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Sym2 V)) := Subsingleton.elim _ _
    rw [eV] at ih
    rw [eE] at hne hl ih
    have hm' : ∀ f, (S.filter (fun i => f ∈ singleSides G O A P i)).card ≤
        (S.filter (fun i => e ∈ singleSides G O A P i)).card := by
      intro f
      have hf := hmax f
      rw [eE] at hf
      exact hf
    let B := S.filter (fun q => e ∈ singleSides G O A P q)
    have hb : B ⊆ S := filter_subset _ _
    obtain ⟨r,n,hr,hcost,h1,h2⟩ :=
      ih (sdiff_subset.trans hs) (fun f q hh => hl f q (List.mem_cons_of_mem _ hh))
    have hsum := card_sdiff_add_card_eq_card hb
    have hsub : (S \ B) ∩ L ⊆ S ∩ L :=
      inter_subset_inter sdiff_subset (Subset.refl _)
    rw [List.length_cons]
    by_cases hsmall : B.card ≤ 1
    · have hone : B.card = 1 := le_antisymm hsmall (card_pos.mpr hne)
      obtain ⟨q,hq⟩ := card_eq_one.mp hone
      have hmem : q ∈ B := hq.symm ▸ mem_singleton_self q
      have hql : q ∈ L := hl e q (List.mem_cons.mpr (Or.inl (by rw [←hq])))
      have hlt : ((S \ B) ∩ L).card < (S ∩ L).card := by
        apply card_lt_card
        refine ⟨hsub,fun hrev => ?_⟩
        exact (mem_sdiff.mp (mem_inter.mp (hrev (mem_inter.mpr ⟨hb hmem,hql⟩))).1).2 hmem
      refine ⟨r,n,hr,?_,?_,?_⟩
      · change n + 9 * gs.length ≤ 8 * (S \ B).card + ((S \ B) ∩ L).card at hcost
        omega
      · intro p hp hp'
        exact h1 p (mem_sdiff.mpr ⟨hp,fun hh =>
          hp' ((card_le_one.mp hsmall _ hh _ hmem).symm ▸ hql)⟩) hp'
      · intro i hi j hj f χ W hpair
        exact (hpair.ne (card_le_one.mp ((hm' f).trans hsmall)
          _ (mem_filter.mpr ⟨hi,hpair.side⟩) _ (mem_filter.mpr ⟨hj,hpair.symm.side⟩))).elim
    obtain ⟨r',m,hr',hm,h1',h2'⟩ := block (B := B) (e := e) hs rfl hm' (by omega)
    have hle := card_le_card hsub
    refine ⟨_,_,hr'.union hr,?_,?_,?_⟩
    · change n + 9 * gs.length ≤ 8 * (S \ B).card + ((S \ B) ∩ L).card at hcost
      omega
    · intro p hp hp' χ W hn
      by_cases hpb : p ∈ B
      · exact (h1' p hpb χ W hn).left
      · exact (h1 p (mem_sdiff.mpr ⟨hp,hpb⟩) hp' χ W hn).right
    · intro i hi j hj f χ W hn
      by_cases hib : i ∈ B
      · exact (h2' i hib j hj f χ W hn).left
      by_cases hjb : j ∈ B
      · exact (h2' j hjb i hi f χ W hn.symm).left
      exact (h2 _ (mem_sdiff.mpr ⟨hi,hib⟩) _ (mem_sdiff.mpr ⟨hj,hjb⟩) f χ W hn).right

theorem Optimal.group_shapes (h : Optimal G O A P)
    (hg : GreedyGrouping (singleSides G O A P) (singleSources G O A P) gs)
    (block : BlockSelector G O A P) :
    ∃ r n, Rate G r n ∧
      n + 9 * gs.length ≤ 8 * (singleSources G O A P).card + (singles G O A P gs).card +
        (privateSingles G O A P gs).card + 2 * (privateHinges G O A P gs).card ∧
      ∀ χ W, CheckShape G O A P χ W → Hit G (r χ) W := by
  let L := singles G O A P gs
  obtain ⟨r,n,hr,hcost,h1,h2⟩ := hg.select_groups (L := L) block (Subset.refl _)
    (fun e q hh => (mem_singles hg).mpr ⟨e,hh⟩)
  obtain ⟨p,hp,hps⟩ := OneNeed.singletons h gs
  refine ⟨_,_,hr.union hp,?_,?_⟩
  · have hle : (singleSources G O A P ∩ L).card ≤ L.card := card_le_card inter_subset_right
    unfold L at *
    omega
  intro χ W hW
  cases hW with
  | one m hm hb hh hg hs hc =>
    have hone : OneNeed G O A P m.owner χ W := ⟨m,hm,rfl,hb,hh,hg,hs,hc⟩
    by_cases hl : m.owner ∈ L
    · exact (hps _ hl χ W hone).right
    exact (h1 _ (hm.single h hb) hl χ W hone).left
  | two q p a z w x hq hp hne aq ap npq npp red unchosen gq gp cq cp =>
    have hpair : PairNeed G O A P s(a,x) q p χ W :=
      ⟨a,z,w,x,⟨hq,hp,hne,aq,ap,npq,npp,red,unchosen,rfl⟩,gq,gp,cq,cp⟩
    exact (h2 _ hq _ hp _ _ _ hpair).left

end Tuza
