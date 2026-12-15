import TuzaLean.ContactRules

/-!
# Selectors at an individual page of a non-singleton block

For a selected page only the side opposite the group center needs its
own two-gate rule. At maximum degree two, both crossing gates can be
tested at once, as there is at most one partner on that side.
-/
noncomputable section
namespace Tuza
open Finset Coloring
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P S : Finset (Finset V)}
  {q r p W : Finset V} {e f : Sym2 V} {χ : V → Bool} {n : ℕ}

def GateNeed (G : SimpleGraph V) (O : Finset (Finset V)) (q : Finset V)
    (χ : V → Bool) (W : Finset V) : Prop :=
  ∃ g ∈ bluePart G O q, g ∈ triangleEdges G W ∧ Cross χ g

def SideNeed (G : SimpleGraph V) (O A P S : Finset (Finset V)) (e : Sym2 V)
    (q : Finset V) (χ : V → Bool) (W : Finset V) : Prop :=
  OneNeed G O A P q χ W ∨ ∃ p ∈ S, ∃ f ≠ e, PairNeed G O A P f q p χ W

theorem GatePair.side (ht : GatePair G O A P e q r) :
    e ∈ singleSides G O A P q := by
  obtain ⟨a,z,w,x,t⟩ := ht
  rw [← t.edge]
  exact t.aq.side t.hq

theorem GatePair.nonprivate (ht : GatePair G O A P e q r) :
    ¬ IsPrivateSource G O A P q := by
  obtain ⟨a,z,w,x,t⟩ := ht
  exact t.npq

theorem GatePair.other_side {g : Sym2 V} (ht : GatePair G O A P f q r)
    (ht' : GatePair G O A P g q p) (he : e ∈ singleSides G O A P q)
    (hf : f ≠ e) (hg : g ≠ e) : f = g := by
  have hq : q ∈ singleSources G O A P := by
    obtain ⟨a,z,w,x,t⟩ := ht
    exact t.hq
  have hcard : (singleSides G O A P q).card = 2 := (chosenPage_free hq).2.2.1
  have hone : ((singleSides G O A P q).erase e).card ≤ 1 := by
    rw [card_erase_of_mem he,hcard]
  exact card_le_one.mp hone _ (mem_erase.mpr ⟨hf,ht.side⟩) _ (mem_erase.mpr ⟨hg,ht'.side⟩)

theorem GatePair.partner (ht : GatePair G O A P f q r)
    (ht' : GatePair G O A P f q p)
    (hq : q ∈ S) (hr : r ∈ S) (hp : p ∈ S)
    (hd : (S.filter (fun i => f ∈ singleSides G O A P i)).card ≤ 2) : r = p := by
  let D := S.filter (fun i => f ∈ singleSides G O A P i)
  have hqin : q ∈ D := mem_filter.mpr ⟨hq,ht.side⟩
  have hone : (D.erase q).card ≤ 1 := by
    rw [card_erase_of_mem hqin]
    change D.card ≤ 2 at hd
    omega
  exact card_le_one.mp hone _ (mem_erase.mpr ⟨ht.ne.symm,mem_filter.mpr ⟨hr,ht.symm.side⟩⟩)
    _ (mem_erase.mpr ⟨ht'.ne.symm,mem_filter.mpr ⟨hp,ht'.symm.side⟩⟩)

variable [Fintype V]

theorem GateNeed.rate (hb : TwoBlue G O q) :
    ∃ v, Rate G v 8 ∧ ∀ χ W, GateNeed G O q χ W → Hit G (v χ) W := by
  have hn : (bluePart G O q).card = 2 := hb
  have hr : ∀ g ∈ bluePart G O q, Rate G (selectWhen g (fun χ => Cross χ g)) 4 :=
    fun _ hg => rate_cross (mem_triangleEdges.mp (mem_inter.mp hg).1).1
  refine ⟨_,(Rate.biUnion_const hr).weaken (by rw [hn]),?_⟩
  rintro χ W ⟨g,hg,hw,hc⟩
  exact ⟨g,mem_biUnion.mpr ⟨g,hg,mem_selectWhen.mpr ⟨hc,rfl⟩⟩,hw⟩

theorem SideNeed.rate (h : Optimal G O A P) (hq : q ∈ S)
    (hQ : q ∈ singleSources G O A P) (he : e ∈ singleSides G O A P q)
    (hn : 2 ≤ n) (hp : IsPrivateSource G O A P q → 3 ≤ n)
    (hd : (∀ f, (S.filter (fun i => f ∈ singleSides G O A P i)).card ≤ 2) ∨ 4 ≤ n) :
    ∃ v, Rate G v n ∧ ∀ χ W, SideNeed G O A P S e q χ W → Hit G (v χ) W := by
  by_cases hpriv : IsPrivateSource G O A P q
  · obtain ⟨v,hv,hh⟩ := OneNeed.rate h hpriv (mem_filter.mp (mem_filter.mp hQ).1).2
    refine ⟨v,hv.weaken (hp hpriv),?_⟩
    rintro χ W (ht|⟨p,_,f,_,ht⟩)
    · exact hh χ W ht
    · exact (ht.contact.nonprivate hpriv).elim
  by_cases hsome : ∃ r ∈ S, ∃ f ≠ e, GatePair G O A P f q r
  · obtain ⟨r,hr,f,hf,ht⟩ := hsome
    rcases hd with hsmall|hlarge
    · obtain ⟨v,hv,hh⟩ := ht.rate h
      refine ⟨v,hv.weaken hn,?_⟩
      rintro χ W (hw|⟨p,hp',g,hg,hw⟩)
      · exact (hpriv hw.isPrivateSource).elim
      have eg := ht.other_side hw.contact he hf hg
      subst g
      have ep := ht.partner hw.contact hq hr hp' (hsmall f)
      subst p
      exact hh χ W hw
    · obtain ⟨a,z,w,x,t⟩ := ht
      refine ⟨_,(rate_cross (G.mem_edgeSet.mpr (t.left h))).weaken hlarge,?_⟩
      rintro χ W (hw|⟨p,hp',g,hg,hw⟩)
      · exact (hpriv hw.isPrivateSource).elim
      have ht : GatePair G O A P f q r := ⟨a,z,w,x,t⟩
      have eg := ht.other_side hw.contact he hf hg
      subst g
      obtain ⟨hw',hc⟩ := t.first_gate h hw
      exact ⟨_,mem_selectWhen.mpr ⟨hc,rfl⟩,hw'⟩
  refine ⟨_,(Rate.empty G).weaken (Nat.zero_le _),?_⟩
  rintro χ W (hw|⟨p,hp',g,hg,hw⟩)
  · exact (hpriv hw.isPrivateSource).elim
  · exact (hsome ⟨p,hp',g,hg,hw.contact⟩).elim

#print axioms SideNeed.rate
end Tuza
