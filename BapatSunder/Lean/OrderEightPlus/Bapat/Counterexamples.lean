import Bapat.Family
import Bapat.WitnessEight

/-! The sharp failure side of the complex rank-at-most-two threshold. -/

open scoped ComplexOrder

namespace BapatUpper

/-- For each order starting at eight there is a complex positive semidefinite
matrix of rank at most two for which the Bapat–Sunder eigenvalue bound fails. -/
theorem counterexample_of_eight_le {n : ℕ} (hn : 8 ≤ n) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef ∧ A.rank ≤ 2 ∧ ¬ Bapat.Bound A := by
  by_cases h : n = 8
  · subst n
    exact counterexample_eight
  · have h' : 9 ≤ n := by omega
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h'
    rw [hk,Nat.add_comm 9 k]
    exact counterexample_add_nine k

#print axioms BapatUpper.counterexample_of_eight_le

end BapatUpper

