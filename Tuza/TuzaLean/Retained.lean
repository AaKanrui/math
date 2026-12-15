import TuzaLean.Classification
import TuzaLean.FreePages

noncomputable section
namespace Tuza
open Finset
open scoped Classical

def retained (G : SimpleGraph V) (O A P : Finset (Finset V)) :=
  edges G (A \ lightPages G O A P) ∪ (edges G A ∩ edges G O) ∪ (edges G P ∩ edges G O)

end Tuza
