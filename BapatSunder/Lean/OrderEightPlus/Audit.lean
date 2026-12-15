import Bapat.Counterexamples
open scoped ComplexOrder

example {n : Nat} (hn : 8 <= n) :
    Exists fun A : Matrix (Fin n) (Fin n) Complex =>
      A.PosSemidef /\ A.rank <= 2 /\ Not (Bapat.Bound A) :=
  BapatUpper.counterexample_of_eight_le hn

#print axioms BapatUpper.counterexample_eight
#print axioms BapatUpper.counterexample_add_nine
#print axioms BapatUpper.counterexample_of_eight_le
