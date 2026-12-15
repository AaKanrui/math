import Bapat.Coefficients
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.NormNum

open Finset Matrix
open scoped Matrix
namespace BapatUpper

variable {R S : Type} [CommSemiring R] [CommSemiring S]

def cof {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i j => A i j * (A.submatrix i.succAbove j.succAbove).permanent

def U : Matrix (Fin 2) (Fin 8) GaussianInt :=
  ![![2, 2, 2, 2, 1, 1, 1, 1],
    ![⟨1,0⟩, ⟨-1,0⟩, ⟨0,1⟩, ⟨0,-1⟩, ⟨1,1⟩, ⟨1,-1⟩, ⟨-1,1⟩, ⟨-1,-1⟩]]

def w : Fin 8 → GaussianInt :=
  ![⟨1,0⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨0,1⟩, ⟨2,-2⟩, ⟨2,2⟩, ⟨-2,-2⟩, ⟨-2,2⟩]

def A : Matrix (Fin 8) (Fin 8) GaussianInt := Uᴴ * U

def form {n : ℕ} [Star R] (B : Matrix (Fin n) (Fin n) R) (v : Fin n → R) : R :=
  ∑ i, ∑ j, star (v i) * B i j * v j


theorem cof_eq {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    cof M = Bapat.F M := by
  ext i j
  exact (Bapat.F_eq_minor M i j).symm

theorem map_perm {n : Type*} [DecidableEq n] [Fintype n] (f : R →+* S)
    (M : Matrix n n R) : f M.permanent = (M.map f).permanent := by
  simp [Matrix.permanent, Matrix.map_apply]

theorem map_cof {n : ℕ} (f : R →+* S) (M : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    (cof M).map f = cof (M.map f) := by
  ext i j
  simp only [cof, Matrix.map_apply, map_mul, map_perm]
  rfl

theorem map_form {n : ℕ} (M : Matrix (Fin n) (Fin n) GaussianInt)
    (v : Fin n → GaussianInt) :
    GaussianInt.toComplex (form M v) =
      form (M.map GaussianInt.toComplex) (GaussianInt.toComplex ∘ v) := by
  simp only [form, map_sum, map_mul, Matrix.map_apply, Function.comp_apply,
    GaussianInt.toComplex_star]
  rfl

open scoped ComplexOrder

def spin (i : Fin 8) (k : Fin 2) : ℂ := GaussianInt.toComplex (U k i)

theorem A_cast : A.map GaussianInt.toComplex = Bapat.gram spin := by
  ext i j
  simp only [A, spin, Bapat.gram, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.map_apply, map_sum, map_mul, GaussianInt.toComplex_star]
  rfl

theorem witness_from_values
    (hp : A.permanent = 13253184)
    (hv : form (cof A) w = 482574336)
    (hn : form (1 : Matrix (Fin 8) (Fin 8) GaussianInt) w = 36) :
    ∃ C : Matrix (Fin 8) (Fin 8) ℂ, C.PosSemidef ∧ C.rank ≤ 2 ∧ ¬Bapat.Bound C := by
  refine ⟨Bapat.gram spin, Bapat.gram_posSemidef _, Bapat.gram_rank_le _, ?_⟩
  rw [← A_cast]
  intro h
  let v : Fin 8 → ℂ := GaussianInt.toComplex ∘ w
  have hp' : (A.map GaussianInt.toComplex).permanent = 13253184 := by
    rw [← map_perm, hp]; exact map_ofNat _ _
  have hv' : form (Bapat.F (A.map GaussianInt.toComplex)) v = 482574336 := by
    rw [← cof_eq, ← map_cof, ← map_form, hv]; exact map_ofNat _ _
  have hn' : form (1 : Matrix (Fin 8) (Fin 8) ℂ) v = 36 := by
    rw [← Matrix.map_one GaussianInt.toComplex, ← map_form, hn]
    · exact map_ofNat _ _
    · exact map_zero _
    · exact map_one _
  have h2 := h.2 v
  rw [hp'] at h2
  have h3 : (star v) ⬝ᵥ (((13253184 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) -
      Bapat.F (A.map GaussianInt.toComplex)) *ᵥ v) =
      (13253184 : ℂ) * form (1 : Matrix (Fin 8) (Fin 8) ℂ) v -
      form (Bapat.F (A.map GaussianInt.toComplex)) v := by
    simp only [Matrix.mulVec, dotProduct, form, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    simp only [Pi.star_apply]
    ring
  rw [h3, hn', hv'] at h2
  have hh := h2.1
  norm_num at hh


/-- Gaussian integer spinors, before applying the embedding into ℂ. -/
def spins (i : Fin 8) (k : Fin 2) : GaussianInt := U k i

theorem A_as_gram : A = Bapat.gram spins := by
  apply Matrix.ext
  intro i j
  simp only [A, spins, Bapat.gram, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

def coeffTable : Fin 9 → GaussianInt := ![⟨16,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨63,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨0,0⟩, ⟨-4,0⟩]

def minorTable : Fin 8 → Fin 8 → GaussianInt :=
  ![![⟨8,0⟩, ⟨-4,0⟩, ⟨2,0⟩, ⟨-1,0⟩, ⟨32,0⟩, ⟨-16,0⟩, ⟨8,0⟩, ⟨-4,0⟩],
   ![⟨8,0⟩, ⟨4,0⟩, ⟨2,0⟩, ⟨1,0⟩, ⟨32,0⟩, ⟨16,0⟩, ⟨8,0⟩, ⟨4,0⟩],
   ![⟨8,0⟩, ⟨0,-4⟩, ⟨-2,0⟩, ⟨0,1⟩, ⟨32,0⟩, ⟨0,-16⟩, ⟨-8,0⟩, ⟨0,4⟩],
   ![⟨8,0⟩, ⟨0,4⟩, ⟨-2,0⟩, ⟨0,-1⟩, ⟨32,0⟩, ⟨0,16⟩, ⟨-8,0⟩, ⟨0,-4⟩],
   ![⟨16,0⟩, ⟨-16,-16⟩, ⟨0,32⟩, ⟨32,-32⟩, ⟨-1,0⟩, ⟨1,1⟩, ⟨0,-2⟩, ⟨-2,2⟩],
   ![⟨16,0⟩, ⟨-16,16⟩, ⟨0,-32⟩, ⟨32,32⟩, ⟨-1,0⟩, ⟨1,-1⟩, ⟨0,2⟩, ⟨-2,-2⟩],
   ![⟨16,0⟩, ⟨16,-16⟩, ⟨0,-32⟩, ⟨-32,-32⟩, ⟨-1,0⟩, ⟨-1,1⟩, ⟨0,2⟩, ⟨2,2⟩],
   ![⟨16,0⟩, ⟨16,16⟩, ⟨0,32⟩, ⟨-32,32⟩, ⟨-1,0⟩, ⟨-1,-1⟩, ⟨0,-2⟩, ⟨2,-2⟩]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
theorem full_coeff (k : Fin 9) :
    Bapat.coeff spins k.val = coeffTable k := by
  fin_cases k <;> rw [Bapat.coeff_expand] <;> decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem minor_coeff (i k : Fin 8) :
    Bapat.coeff (spins ∘ i.succAbove) k.val = minorTable i k := by
  fin_cases i <;> fin_cases k <;> rw [Bapat.coeff_expand] <;> decide

/-- Replacing a sum on an initial segment by a sum over its finite index type. -/
theorem initial_sum {n : ℕ} (f : ℕ → GaussianInt) :
    (∑ k ∈ range n, f k) = ∑ k : Fin n, f k.val :=
  (Fin.sum_univ_eq_sum_range f n).symm

theorem minor_as_cross (i j : Fin 8) :
    A.submatrix i.succAbove j.succAbove =
      Bapat.cross (spins ∘ i.succAbove) (spins ∘ j.succAbove) := by
  rw [A_as_gram]
  rfl

set_option maxRecDepth 5000 in
theorem p_value : A.permanent = 13253184 := by
  rw [A_as_gram, Bapat.permanent_gram]
  simp only [Fintype.card_fin]
  rw [initial_sum]
  simp only [full_coeff]
  decide

def cofFast (i j : Fin 8) : GaussianInt :=
  A i j * ∑ k : Fin 8, (k.val.factorial : GaussianInt) *
    ((7 - k.val).factorial : GaussianInt) * star (minorTable i k) * minorTable j k

theorem cof_fast : cof A = cofFast := by
  apply Matrix.ext
  intro i j
  unfold cof cofFast
  rw [minor_as_cross, Bapat.permanent_cross]
  simp only [Fintype.card_fin]
  rw [initial_sum]
  simp only [minor_coeff]

set_option maxRecDepth 5000 in
theorem q_value : form (cof A) w = 482574336 := by
  rw [cof_fast]
  decide

theorem norm_value : form (1 : Matrix (Fin 8) (Fin 8) GaussianInt) w = 36 := by
  decide

/-- Unconditional counterexample from the canonical matrix permanent and
permanental cofactor matrix.  All numbers are checked in Lean's kernel. -/
theorem counterexample_eight :
    ∃ C : Matrix (Fin 8) (Fin 8) ℂ, C.PosSemidef ∧ C.rank ≤ 2 ∧ ¬Bapat.Bound C :=
  witness_from_values p_value q_value norm_value

#print axioms counterexample_eight

end BapatUpper
