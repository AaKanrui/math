import Bapat.Coefficients
import Bapat.KernelForms

open Finset Matrix Polynomial
open scoped ComplexOrder Matrix
noncomputable section
namespace BapatUpper

def spinOf {ι : Type*} (z : ι → ℂ) (i : ι) : Fin 2 → ℂ := ![1, z i]

theorem coeff0_linear_prod {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (∏ i ∈ s, (1 + C (z i)*X : ℂ[X])).coeff 0 = 1 := by
  simp [Polynomial.coeff_zero_prod, Polynomial.coeff_X_zero]

theorem coeff1_linear_prod {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    (∏ i ∈ s, (1 + C (z i)*X : ℂ[X])).coeff 1 = ∑ i ∈ s, z i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Polynomial.coeff_mul]
    rw [show Finset.antidiagonal 1 = {(0,1), (1,0)} by decide]
    simp [ih, coeff0_linear_prod, Polynomial.coeff_X_zero, Polynomial.coeff_X_one, Polynomial.coeff_one, add_comm]

def qcoeff {n : ℕ} (z : Fin (n+1) → ℂ) (i : Fin (n+1)) (k : Fin (n+1)) :=
  Bapat.coeff (spinOf (z ∘ i.succAbove)) k.val

theorem qcoeff_zero {n : ℕ} (z : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    qcoeff z i 0 = 1 := by
  simpa [qcoeff, Bapat.coeff, Bapat.form, spinOf] using
    coeff0_linear_prod (Finset.univ : Finset (Fin n)) (z ∘ i.succAbove)

theorem qcoeff_one {n : ℕ} (z : Fin (n+2) → ℂ) (i : Fin (n+2)) (hz : ∑ j, z j = 0) :
    qcoeff z i 1 = -z i := by
  have h := Fin.sum_univ_succAbove z i
  have h' : (∑ j : Fin (n+1), z (i.succAbove j)) = -z i := by
    rw [hz] at h
    linear_combination -h
  simpa [qcoeff, Bapat.coeff, Bapat.form, spinOf, h'] using
    coeff1_linear_prod (Finset.univ : Finset (Fin (n+1))) (z ∘ i.succAbove)

theorem F_spinOf {n : ℕ} (z : Fin (n+1) → ℂ) (i j : Fin (n+1)) :
    Bapat.F (Bapat.gram (spinOf z)) i j = (1 + star (z i)*z j) *
      (∑ k : Fin (n+1), (k.val.factorial : ℂ)*((n-k.val).factorial : ℂ) *
        (star (qcoeff z i k)*qcoeff z j k)) := by
  rw [Bapat.F_eq_minor]
  have hm : (Bapat.gram (spinOf z)).submatrix i.succAbove j.succAbove =
     Bapat.cross (spinOf (z ∘ i.succAbove)) (spinOf (z ∘ j.succAbove)) := rfl
  rw [hm, Bapat.permanent_cross]
  simp only [Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
  simp only [Bapat.gram, Matrix.of_apply, Fin.sum_univ_two, spinOf, Matrix.cons_val_zero,
    Matrix.cons_val_one, star_one, mul_one, qcoeff]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

def T {ι : Type*} [Fintype ι] (z : ι → ℂ) : ℝ := ∑ i, Complex.normSq (z i)

theorem test_one {n : ℕ} (z : Fin (n+2) → ℂ) (hz : ∑ j, z j = 0) :
    testVector (fun i => star (z i)) (qcoeff z) 1 = -(T z : ℂ) := by
  simp only [testVector, qcoeff_one z _ hz, mul_neg, Finset.sum_neg_distrib,
    T, Complex.ofReal_sum, Complex.star_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]

theorem test_zero {n : ℕ} (z : Fin (n+2) → ℂ) :
    testVector (fun i => star (z i)) (fun i k => z i*qcoeff z i k) 0 = (T z : ℂ) := by
  simp only [testVector, qcoeff_zero, mul_one, T, Complex.ofReal_sum, Complex.star_def]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, Complex.mul_conj]

def weight (n : ℕ) (k : Fin (n+1)) : ℝ :=
  (k.val.factorial : ℝ) * ((n-k.val).factorial : ℝ)

theorem weight_nonneg (n : ℕ) (k : Fin (n+1)) : 0 ≤ weight n k := by
  unfold weight
  positivity

theorem weightedSquares_re {n : ℕ} (x : Fin (n+1) → ℂ) :
    (∑ k, (weight n k : ℂ) * (star (x k)*x k)).re =
    ∑ k, weight n k * Complex.normSq (x k) := by
  rw [← Complex.ofReal_re (∑ k, weight n k * Complex.normSq (x k)), Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (star (x k)) (x k), Complex.star_def, Complex.mul_conj, Complex.ofReal_mul]

theorem rayleigh_lower {n : ℕ} (z : Fin (n+2) → ℂ) (hz : ∑ j, z j = 0) :
    (((n+1).factorial : ℝ) + (n.factorial : ℝ)) * (T z)^2 ≤
      (∑ i, ∑ j, star (star (z i)) * Bapat.F (Bapat.gram (spinOf z)) i j * star (z j)).re := by
  simp only [F_spinOf]
  rw [weighted_gram_product]
  simp_rw [show ∀ k : Fin (n+2),
      ((k.val.factorial : ℂ)*(((n+1)-k.val).factorial : ℂ)) =
        (weight (n+1) k : ℂ) by intro k; simp [weight]]
  rw [Complex.add_re, weightedSquares_re, weightedSquares_re]
  have hn1 := Finset.single_le_sum (f := fun k : Fin (n+2) =>
      weight (n+1) k * Complex.normSq (testVector (fun i => star (z i)) (qcoeff z) k))
    (fun k _ => mul_nonneg (weight_nonneg _ _) (Complex.normSq_nonneg _)) (Finset.mem_univ 1)
  have hn0 := Finset.single_le_sum (f := fun k : Fin (n+2) =>
      weight (n+1) k * Complex.normSq (testVector (fun i => star (z i))
        (fun i k => z i * qcoeff z i k) k))
    (fun k _ => mul_nonneg (weight_nonneg _ _) (Complex.normSq_nonneg _)) (Finset.mem_univ 0)
  dsimp only at hn1 hn0
  rw [test_one z hz] at hn1
  rw [test_zero z] at hn0
  simp only [weight, Fin.val_zero, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.sub_zero] at hn0
  have hi : (1 : Fin (n+2)).val = 1 := rfl
  simp only [weight, hi, Nat.factorial_one, Nat.cast_one, one_mul, Nat.add_sub_cancel] at hn1
  rw [Complex.normSq_neg, Complex.normSq_ofReal] at hn1
  rw [Complex.normSq_ofReal] at hn0
  unfold weight
  calc
    _ = (n.factorial : ℝ) * (T z * T z) + ((n+1).factorial : ℝ) * (T z * T z) := by ring
    _ ≤ _ := add_le_add hn1 hn0

#print axioms rayleigh_lower

end BapatUpper
end
