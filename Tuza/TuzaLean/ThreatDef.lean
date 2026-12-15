import TuzaLean.Switch
import TuzaLean.Gates

noncomputable section
namespace Tuza
open Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {O A S P : Finset (Finset V)}
  {R J T U W : Finset V} {g f e : Sym2 V}

structure Threat (G : SimpleGraph V) (O A P : Finset (Finset V))
    (J W : Finset V) (g f e : Sym2 V) : Prop where
  tri : G.IsNClique 3 W
  page : J ∈ A
  light : ∀ R ∈ O, Meet G R J → OneBlue G (A ∪ P) R
  gate : g ∈ triangleEdges G J
  gateRed : g ∉ edges G O
  freeRoot : f ∈ edges G (O \ touched G O A)
  free : f ∉ edges G P
  base : e ∈ edges G P
  red : e ∉ edges G O
  shape : triangleEdges G W = {g,f,e}

end Tuza
