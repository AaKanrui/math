import Bapat.Five.Proof

open Matrix
open scoped Matrix ComplexOrder
namespace Bapat

/-- A stronger fourth-moment estimate for the actual, unnormalized matrix. -/
theorem fourth_moment_five {A : Matrix (Fin 5) (Fin 5) ℂ} (ha : A.PosSemidef)
    (hr : A.rank ≤ 2) : ((F A ^ 4).trace).re ≤ 2 * A.permanent.re ^ 4 := by
  apply Five.moment_of_unit _ ha hr
  intro u hu
  have h := Five.nonnegative hu
  rw [Five.raw_eq hu] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

example {A : Matrix (Fin 5) (Fin 5) ℂ} (ha : A.PosSemidef) (hr : A.rank ≤ 2) :
    (A.permanent • (1 : Matrix (Fin 5) (Fin 5) ℂ) - F A).PosSemidef := bound_five ha hr

#print axioms Bapat.bound_five
#print axioms Bapat.fourth_moment_five
#print axioms Bapat.Five.Equations.closed
#print axioms Bapat.Five.grams

end Bapat
