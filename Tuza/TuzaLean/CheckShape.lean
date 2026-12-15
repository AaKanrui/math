import TuzaLean.PrivatePage
import TuzaLean.Selection

/-! Concrete oriented forms of a dangerous one- or two-gate contact. -/
noncomputable section
namespace Tuza
open scoped Classical

variable {V : Type*}

def IsPrivateSource (G : SimpleGraph V) (O A P : Finset (Finset V)) (q : Finset V) : Prop :=
  ∃ m : Marked.Mark V, Marked.Private G O (A ∪ P) m ∧ m.owner = q

/-- Tail a, head z, free-page apex x. -/
structure Arm (G : SimpleGraph V) (O A P : Finset (Finset V))
    (q : Finset V) (a z x : V) : Prop where
  shape : ∃ b : V, q = {a,b,z} ∧ s(a,b) ∈ redPart G O q ∧
    FreePage G O A P q {a,b,x}

inductive CheckShape (G : SimpleGraph V) (O A P : Finset (Finset V)) (χ : V → Bool)
    (W : Finset V) : Prop
  | one (m : Marked.Mark V)
      (hp : Marked.Private G O (A ∪ P) m) (hb : TwoBlue G O m.owner)
      (hinge : m.hinge ∈ triangleEdges G W)
      (gate : s(m.a,m.z) ∈ triangleEdges G W)
      (same : ¬ Cross χ m.hinge) (cross : Cross χ s(m.a,m.z))
  | two (q r : Finset V) (a z w x : V)
      (hq : q ∈ singleSources G O A P) (hr : r ∈ singleSources G O A P)
      (hne : q ≠ r)
      (aq : Arm G O A P q a z x) (ar : Arm G O A P r a w x)
      (npq : ¬ IsPrivateSource G O A P q) (npr : ¬ IsPrivateSource G O A P r)
      (red : G.Adj z w) (unchosen : s(z,w) ∉ edges G O)
      (gq : s(a,z) ∈ triangleEdges G W) (gr : s(a,w) ∈ triangleEdges G W)
      (cq : Cross χ s(a,z)) (cr : Cross χ s(a,w))

end Tuza
