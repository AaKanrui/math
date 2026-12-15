import Mathlib

/-! # Bapat–Sunder: canonical matrices

The convention for a permutation is the one used by `Matrix.permanent`:
column j chooses row σ j. Thus F i j is precisely the sum of all products
containing the position (i,j), even when the scalar at it is zero.
-/

open Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder

noncomputable section
namespace Bapat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {R : Type} [CommSemiring R]

def gram [Star R] (u : ι → Fin 2 → R) : Matrix ι ι R :=
  Matrix.of fun i j => ∑ k, star (u i k) * u j k

def F (A : Matrix ι ι R) : Matrix ι ι R :=
  Matrix.of fun i j => ∑ σ : Equiv.Perm ι,
    if σ j = i then ∏ k, A (σ k) k else 0

def Bound (A : Matrix ι ι ℂ) : Prop :=
  (A.permanent • (1 : Matrix ι ι ℂ) - F A).PosSemidef


omit [Fintype ι] [DecidableEq ι] in
theorem gram_eq [Star R] (u : ι → Fin 2 → R) :
    gram u = (Matrix.of fun k i => u i k)ᴴ * (Matrix.of fun k i => u i k) := by
  ext i j
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]

omit [DecidableEq ι] in
theorem gram_posSemidef (u : ι → Fin 2 → ℂ) : (gram u).PosSemidef := by
  rw [gram_eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

omit [DecidableEq ι] in
theorem gram_rank_le (u : ι → Fin 2 → ℂ) : (gram u).rank ≤ 2 := by
  rw [gram_eq, Matrix.rank_conjTranspose_mul_self]
  simpa using (Matrix.of fun k i => u i k).rank_le_card_height

theorem F_apply (A : Matrix ι ι R) (i j : ι) :
    F A i j = ∑ σ : Perm ι, if σ j = i then ∏ k, A (σ k) k else 0 := rfl

theorem F_sum_col (A : Matrix ι ι R) (j : ι) :
    ∑ i, F A i j = A.permanent := by
  simp only [F_apply, Matrix.permanent]
  rw [Finset.sum_comm]
  simp

theorem F_sum_row (A : Matrix ι ι R) (i : ι) :
    ∑ j, F A i j = A.permanent := by
  simp only [F_apply, Matrix.permanent]
  rw [Finset.sum_comm]
  simp [Equiv.apply_eq_iff_eq_symm_apply]

theorem F_mulVec_one (A : Matrix ι ι R) :
    F A *ᵥ (fun _ => 1) = fun _ => A.permanent := by
  ext i
  simp [Matrix.mulVec, dotProduct, F_sum_row]

theorem F_relabel (A : Matrix ι ι R) (r c : Perm ι) (i j : ι) :
    F (A.submatrix r c) i j = F A (r i) (c j) := by
  let e : Perm ι ≃ Perm ι := (Equiv.mulLeft r).trans (Equiv.mulRight c⁻¹)
  simp only [F_apply, Matrix.submatrix_apply]
  apply Fintype.sum_equiv e
  intro σ
  have eq : e σ (c j) = r (σ j) := by simp [e]
  simp only [eq, Equiv.apply_eq_iff_eq]
  split_ifs
  · apply Fintype.prod_equiv c
    intro k
    simp [e]
  · rfl

theorem F_zero_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    F A 0 0 = A 0 0 * (A.submatrix Fin.succ Fin.succ).permanent := by
  rw [F_apply, ← (Perm.decomposeFin (n := n)).symm.sum_comp,
    Fintype.sum_prod_type]
  simp [Perm.decomposeFin_symm_apply_zero, Fin.prod_univ_succ,
    Perm.decomposeFin_symm_apply_succ, Matrix.permanent, Finset.mul_sum]

theorem F_eq_minor {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    F A i j = A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  have h := F_relabel A i.cycleRange.symm j.cycleRange.symm 0 0
  rw [F_zero_zero] at h
  simpa [Matrix.submatrix_submatrix, Function.comp_def] using h.symm

end Bapat
end

