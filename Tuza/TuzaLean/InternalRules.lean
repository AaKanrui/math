import TuzaLean.SideRules

/-!
# The contact graph on the selected pages

In a block of three selected pages, the absent contact between two of
them makes the third a common center of every internal contact. In a
block of two, an internal contact rules out both private-source charges.
-/
noncomputable section
namespace Tuza
open Finset Coloring
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P T : Finset (Finset V)}
  {q r p W : Finset V} {e : Sym2 V} {χ : V → Bool}

def Interior (G : SimpleGraph V) (O A P T : Finset (Finset V)) (e : Sym2 V)
    (χ : V → Bool) (W : Finset V) : Prop :=
  ∃ q ∈ T, ∃ r ∈ T, PairNeed G O A P e q r χ W

namespace Interior

theorem star (h : Optimal G O A P) (e : Sym2 V) (ht : T.card = 3) :
    ∃ q r p, r ≠ p ∧ T = {q,r,p} ∧ ¬ GatePair G O A P e r p := by
  obtain ⟨q,r,p,hqr,hqp,hrp,rfl⟩ := card_eq_three.mp ht
  by_cases hr : GatePair G O A P e r p
  · by_cases hq : GatePair G O A P e q p
    · exact ⟨p,q,r,hqr,by ext; simp; tauto,fun hqr => GatePair.no_triangle h hqr hq hr⟩
    · exact ⟨r,q,p,hqp,by ext; simp; tauto,hq⟩
  exact ⟨q,r,p,hrp,rfl,hr⟩

theorem of_star (hn : ¬ GatePair G O A P e r p)
    (hi : Interior G O A P {q,r,p} e χ W) :
    PairNeed G O A P e q r χ W ∨ PairNeed G O A P e q p χ W := by
  obtain ⟨u,hu,v,hv,t⟩ := hi
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl
  · exact (t.ne rfl).elim
  · exact Or.inl t
  · exact Or.inr t
  · exact Or.inl t.symm
  · exact (t.ne rfl).elim
  · exact (hn t.contact).elim
  · exact Or.inr t.symm
  · exact (hn t.symm.contact).elim
  · exact (t.ne rfl).elim

theorem of_pair (hi : Interior G O A P {q,r} e χ W) : PairNeed G O A P e q r χ W := by
  obtain ⟨u,hu,v,hv,t⟩ := hi
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact (t.ne rfl).elim
  · exact t
  · exact t.symm
  · exact (t.ne rfl).elim

variable [Fintype V]

theorem three (h : Optimal G O A P) (e : Sym2 V) (ht : T.card = 3) :
    ∃ v, Rate G v 3 ∧ ∀ χ W, Interior G O A P T e χ W → Hit G (v χ) W := by
  obtain ⟨q,r,p,hne,rfl,hn⟩ := star h e ht
  by_cases h₁ : GatePair G O A P e q r
  · by_cases h₂ : GatePair G O A P e q p
    · obtain ⟨v,hv,hh⟩ := h₁.rate_pair h₂ hne h
      exact ⟨v,hv,fun χ W hw => hh χ W (of_star hn hw)⟩
    · obtain ⟨v,hv,hh⟩ := h₁.rate h
      refine ⟨v,hv.weaken (by decide),?_⟩
      intro χ W hw
      exact hh χ W ((of_star hn hw).resolve_right (fun t => h₂ t.contact))
  by_cases h₂ : GatePair G O A P e q p
  · obtain ⟨v,hv,hh⟩ := h₂.rate h
    refine ⟨v,hv.weaken (by decide),?_⟩
    intro χ W hw
    exact hh χ W ((of_star hn hw).resolve_left (fun t => h₁ t.contact))
  refine ⟨_,(Rate.empty G).weaken (Nat.zero_le _),?_⟩
  intro χ W hw
  exact ((of_star hn hw).elim (fun t => h₁ t.contact) (fun t => h₂ t.contact)).elim

/-- In a two-page block use rates (3,0) or (2,2) for each outside
rule and the single inside rule respectively. -/
theorem two (h : Optimal G O A P) (e : Sym2 V) (ht : T.card = 2) :
    ∃ v n m, Rate G v m ∧ 2 ≤ n ∧ (∀ q ∈ T, IsPrivateSource G O A P q → 3 ≤ n) ∧
      n * 2 + m ≤ 6 ∧ ∀ χ W, Interior G O A P T e χ W → Hit G (v χ) W := by
  obtain ⟨q,r,_,rfl⟩ := card_eq_two.mp ht
  by_cases t : GatePair G O A P e q r
  · obtain ⟨v,hv,hh⟩ := t.rate h
    refine ⟨v,2,2,hv,le_rfl,?_,by decide,fun χ W hw => hh χ W (of_pair hw)⟩
    intro i hi hp
    rcases mem_insert.mp hi with rfl|h'
    · exact (t.nonprivate hp).elim
    · rw [mem_singleton.mp h'] at hp
      exact (t.symm.nonprivate hp).elim
  exact ⟨_,3,0,Rate.empty G,by decide,fun _ _ _ => le_rfl,by decide,
    fun _ _ hw => (t (of_pair hw).contact).elim⟩

end Interior
#print axioms Interior.three
#print axioms Interior.two
end Tuza
