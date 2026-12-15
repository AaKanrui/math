import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace BapatUpper

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def testVector (v : ι → ℂ) (a : ι → κ → ℂ) (k : κ) :=
  ∑ i, v i * a i k

omit [Fintype κ] in
theorem cross_sum_eq (v : ι → ℂ) (a : ι → κ → ℂ) (k : κ) :
    (∑ i, ∑ j, star (v i) * (star (a i k) * a j k) * v j) =
      star (testVector v a k) * testVector v a k := by
  simp only [testVector, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem weighted_cross_sum (v : ι → ℂ) (a : ι → κ → ℂ) (weight : κ → ℂ) :
    (∑ i, ∑ j, star (v i) * (∑ k, weight k * (star (a i k) * a j k)) * v j) =
      ∑ k, weight k * (star (testVector v a k) * testVector v a k) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  rw [← cross_sum_eq, Finset.mul_sum]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem weighted_gram_product (v z : ι → ℂ) (a : ι → κ → ℂ) (weight : κ → ℂ) :
    (∑ i, ∑ j, star (v i) *
        ((1 + star (z i)*z j) * (∑ k, weight k * (star (a i k)*a j k))) * v j)
      = (∑ k, weight k * (star (testVector v a k) * testVector v a k)) +
        (∑ k, weight k * (star (testVector v (fun i k => z i*a i k) k) *
                           testVector v (fun i k => z i*a i k) k)) := by
  rw [← weighted_cross_sum, ← weighted_cross_sum]
  simp only [Finset.sum_add_distrib.symm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib.symm, star_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

end BapatUpper
