import TuzaLean.PrivateRules

/-! # Two-gate contacts, indexed by the common free side -/
noncomputable section
namespace Tuza
open Finset Coloring FaceStats
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A P S : Finset (Finset V)}
  {q r p W : Finset V} {e f : Sym2 V} {a z w x c y b u : V} {χ : V → Bool}

structure ContactData (G : SimpleGraph V) (O A P : Finset (Finset V))
    (e : Sym2 V) (q r : Finset V) (a z w x : V) : Prop where
  hq : q ∈ singleSources G O A P
  hr : r ∈ singleSources G O A P
  hne : q ≠ r
  aq : Arm G O A P q a z x
  ar : Arm G O A P r a w x
  npq : ¬ IsPrivateSource G O A P q
  npr : ¬ IsPrivateSource G O A P r
  red : G.Adj z w
  unchosen : s(z,w) ∉ edges G O
  edge : s(a,x) = e

def PairNeed (G : SimpleGraph V) (O A P : Finset (Finset V)) (e : Sym2 V)
    (q r : Finset V) (χ : V → Bool) (W : Finset V) : Prop :=
  ∃ a z w x, ContactData G O A P e q r a z w x ∧
    s(a,z) ∈ triangleEdges G W ∧ s(a,w) ∈ triangleEdges G W ∧
    Cross χ s(a,z) ∧ Cross χ s(a,w)

theorem ContactData.symm (t : ContactData G O A P e q r a z w x) :
    ContactData G O A P e r q a w z x :=
  ⟨t.hr,t.hq,t.hne.symm,t.ar,t.aq,t.npr,t.npq,t.red.symm,by rw [Sym2.eq_swap]; exact t.unchosen,t.edge⟩

theorem PairNeed.symm (ht : PairNeed G O A P e q r χ W) : PairNeed G O A P e r q χ W := by
  obtain ⟨a,z,w,x,t,hg,hg',hc,hc'⟩ := ht
  exact ⟨a,w,z,x,t.symm,hg',hg,hc',hc⟩

theorem PairNeed.side (ht : PairNeed G O A P e q r χ W) :
    e ∈ singleSides G O A P q := by
  obtain ⟨a,z,w,x,t,_⟩ := ht
  rw [← t.edge]
  exact t.aq.side t.hq

theorem PairNeed.ne (ht : PairNeed G O A P e q r χ W) : q ≠ r := by
  obtain ⟨a,z,w,x,t,_⟩ := ht
  exact t.hne

end Tuza
