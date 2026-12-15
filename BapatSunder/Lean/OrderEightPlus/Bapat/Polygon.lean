import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

open Finset Polynomial
namespace BapatUpper

theorem eval_polygon {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (d : ℂ) :
    (∏ i ∈ range m, (1 - d * ζ^i)) = 1 - d^m := by
  by_cases hd : d = 0
  · simp [hd, zero_pow (Nat.ne_of_gt hm)]
  have h := X_pow_sub_C_eq_prod hζ hm (one_pow m)
  have e := congrArg (Polynomial.eval d⁻¹) h
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_one] at e
  calc
    (∏ i ∈ range m, (1-d*ζ^i)) =
        ∏ i ∈ range m, d * (d⁻¹-ζ^i) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [mul_sub, mul_inv_cancel₀ hd]
    _ = d^m * (d⁻¹^m - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← e]
    _ = 1 - d^m := by
      rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hd, one_pow, mul_one]

theorem polynomial_polygon {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m)
    (a : ℂ) :
    (∏ i ∈ range m, ((1 : Polynomial ℂ) + C (a * ζ^i) * X)) =
      1 - C ((-a)^m) * X^m := by
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_pow]
  calc
    _ = ∏ i ∈ range m, (1 - (-a*x)*ζ^i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      ring
    _ = _ := by rw [eval_polygon hζ hm, mul_pow]

end BapatUpper
