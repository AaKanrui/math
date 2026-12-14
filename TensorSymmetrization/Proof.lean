import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Tensor symmetrization (MathOverflow 492380)

The exact counterexample uses complex Kronecker products, the swap average,
and the power-series matrix exponential. The last three lemmas address
the weighted variance and growth estimates for arbitrary sizes.
-/

noncomputable section
namespace TensorSymmetrization.Exact

open scoped ComplexOrder Kronecker Matrix
open Matrix

abbrev Site := Bool × Bool
abbrev Mat := Matrix Site Site ℂ
abbrev Vec := Site → ℂ

/-- Evaluate the matrix exponential from the scalar series on each of P and 1−P. -/
theorem exp_projector (P : Mat) (hp : P * P = P) (z : ℂ) :
    NormedSpace.exp ℂ (z • P) = 1 + (Complex.exp z - 1) • P := by
  have hpowers (n : ℕ) : P ^ (n+1) = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, hp]
  have hs := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const P).add
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (0 : ℂ)).smul_const (1-P))
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_zero, one_smul] at hs
  rw [NormedSpace.exp_eq_tsum]
  refine Eq.trans ?_ (hs.tsum_eq.trans ?_)
  · apply tsum_congr
    intro n
    cases n with
    | zero => simp
    | succ n => simp [smul_pow, hpowers, smul_smul]
  · rw [sub_smul, one_smul]
    abel

def rank (x y : Vec) : Mat := Matrix.of fun i j => x i * y j

theorem rank_mul (x y u v : Vec) :
    rank x y * rank u v = (y ⬝ᵥ u) • rank x v := by
  ext i j
  simp only [Matrix.mul_apply, rank, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem trace_rank (x y : Vec) : Matrix.trace (rank x y) = x ⬝ᵥ y := rfl

def projector (v : Vec) (d : ℂ) : Mat := d⁻¹ • rank v v

theorem proj_idem (v : Vec) (d : ℂ) (hn : v ⬝ᵥ v = d) :
    projector v d * projector v d = projector v d := by
  unfold projector
  rw [Matrix.smul_mul, Matrix.mul_smul, rank_mul, hn, smul_smul, smul_smul]
  by_cases hd : d = 0
  · simp [hd]
  congr 1
  field_simp

theorem proj_orth (v w : Vec) (d e : ℂ) (h : v ⬝ᵥ w = 0) :
    projector v d * projector w e = 0 := by
  simp [projector, Matrix.smul_mul, Matrix.mul_smul, rank_mul, h]

def p (b : Bool) (i : Site) : ℂ := if i.1 = b then 1 else 0
def r (b : Bool) (i : Site) : ℂ := p b i + (if i.2 = b then 1 else 0)
def h (i : Site) : ℂ := p false i - (if i.2 = false then 1 else 0)

theorem pp (b : Bool) : p b ⬝ᵥ p b = 2 := by
  cases b <;> norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, p]
theorem rr (b : Bool) : r b ⬝ᵥ r b = 6 := by
  cases b <;> norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, r, p]
theorem hh : h ⬝ᵥ h = 2 := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, h, p]
theorem rh (b : Bool) : r b ⬝ᵥ h = 0 := by
  cases b <;> norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, r, h, p]
theorem pq : p false ⬝ᵥ p true = 0 := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, p]
theorem rs : r false ⬝ᵥ r true = 2 := by
  norm_num [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, p, r]

def z : ℂ := (Real.log 4 : ℝ)
def slot (b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = b ∧ j = b then 2*z else 0
def J : Matrix Bool Bool ℂ := Matrix.of fun _ _ => 1
def input (b : Bool) : Mat := slot b ⊗ₖ J

/-- Mean of the identity and the simultaneous row/column swap of tensor slots. -/
def symm₂ (A : Mat) : Mat := (2 : ℂ)⁻¹ • (A + A.submatrix Prod.swap Prod.swap)

theorem input_proj (b : Bool) :
    input b = (4*z) • projector (p b) 2 := by
  ext i j
  simp [input, slot, J, projector, rank, p, Matrix.kroneckerMap_apply]
  split_ifs <;> first | ring1 | tauto

theorem avg_proj (b : Bool) :
    symm₂ (input b) = (3*z) • projector (r b) 6 + z • projector h 2 := by
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  cases b <;> cases i₁ <;> cases i₂ <;> cases j₁ <;> cases j₂ <;>
    norm_num [symm₂, input, slot, J, projector, rank, p, r, h, Matrix.kroneckerMap_apply] <;> ring

theorem input_psd (b : Bool) : (input b).PosSemidef := by
  let W : Matrix Unit Site ℂ := Matrix.of fun _ i =>
    if i.1 = b then (Real.sqrt (2 * Real.log 4) : ℝ) else 0
  have hs : (↑(Real.sqrt (2 * Real.log 4)) : ℂ) * ↑(Real.sqrt (2 * Real.log 4)) =
      2 * z := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (by positivity)]
    simp [z]
  have eq : input b = Wᴴ * W := by
    ext i j
    by_cases hi : i.1 = b <;> by_cases hj : j.1 = b <;>
      simp [input, W, J, slot, Matrix.kroneckerMap_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, hi, hj, hs, -Real.sqrt_mul, -Real.sqrt_mul']
  rw [eq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem ebase : Complex.exp z = 4 := by
  rw [z, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
  norm_num

theorem exp_input (b : Bool) :
    NormedSpace.exp ℂ (input b) = 1 + (255 : ℂ) • projector (p b) 2 := by
  rw [input_proj, exp_projector _ (proj_idem _ _ (pp b))]
  have he := Complex.exp_nat_mul z 4
  norm_num [ebase] at he
  rw [he]
  norm_num

theorem exp_avg (b : Bool) : NormedSpace.exp ℂ (symm₂ (input b)) =
    1 + (63 : ℂ) • projector (r b) 6 + (3 : ℂ) • projector h 2 := by
  have h₁ := proj_orth (r b) h 6 2 (rh b)
  have h₂ := proj_orth h (r b) 2 6 (by rw [dotProduct_comm, rh])
  have hc : Commute ((3*z) • projector (r b) 6) (z • projector h 2) := by
    show _ * _ = _ * _
    simp only [Matrix.smul_mul, Matrix.mul_smul, h₁, h₂, smul_zero]
  rw [avg_proj, Matrix.exp_add_of_commute ℂ _ _ hc, exp_projector _ (proj_idem _ _ (rr b)),
    exp_projector _ (proj_idem _ _ hh), ebase]
  have he := Complex.exp_nat_mul z 3
  norm_num [ebase] at he
  rw [he, mul_add, mul_one, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, h₁]
  norm_num

theorem trace_before :
    Matrix.trace (NormedSpace.exp ℂ (input false) * NormedSpace.exp ℂ (input true)) = 514 := by
  rw [exp_input, exp_input]
  norm_num [projector, add_mul, mul_add, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
    rank_mul, pq, Matrix.trace_smul, trace_rank, pp, Matrix.trace_one, Site]

theorem trace_after :
    Matrix.trace (NormedSpace.exp ℂ (symm₂ (input false)) *
      NormedSpace.exp ℂ (symm₂ (input true))) = 586 := by
  have hr : h ⬝ᵥ r true = 0 := by rw [dotProduct_comm, rh]
  rw [exp_avg, exp_avg]
  norm_num [projector, add_mul, mul_add, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
    rank_mul, rh, hr, hh, rs, Matrix.trace_smul, trace_rank, rr, Matrix.trace_one, Site]

/-- Two commuting PSD simple tensors whose trace strictly increases upon averaging. -/
theorem counterexample :
    ∃ A B C D : Matrix Bool Bool ℂ,
      let a := A ⊗ₖ B
      let b := C ⊗ₖ D
      a.PosSemidef ∧ b.PosSemidef ∧ Commute a b ∧
      Matrix.trace (NormedSpace.exp ℂ a * NormedSpace.exp ℂ b) <
        Matrix.trace (NormedSpace.exp ℂ (symm₂ a) * NormedSpace.exp ℂ (symm₂ b)) := by
  refine ⟨slot false, J, slot true, J, input_psd false, input_psd true, ?_, ?_⟩
  · change Commute (input false) (input true)
    have hp := proj_orth (p false) (p true) 2 2 pq
    have hq := proj_orth (p true) (p false) 2 2 (by rw [dotProduct_comm, pq])
    rw [input_proj, input_proj]
    show _ * _ = _ * _
    simp only [Matrix.smul_mul, Matrix.mul_smul, hp, hq, smul_zero]
  · change Matrix.trace (NormedSpace.exp ℂ (input false) * NormedSpace.exp ℂ (input true)) <
      Matrix.trace (NormedSpace.exp ℂ (symm₂ (input false)) *
        NormedSpace.exp ℂ (symm₂ (input true)))
    rw [trace_before, trace_after]
    norm_num

end TensorSymmetrization.Exact
end

namespace TensorSymmetrization

/-- Centered coordinate functions with the same squared norm and zero
cross terms. Counting measure suffices; normalization can be folded into f. -/
theorem weighted_variance {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → ℝ) (f : ι → Ω → ℝ) (v : ℝ)
    (cov : ∀ i j, (∑ x, f i x * f j x) = if i = j then v else 0) :
    (∑ x, (∑ i, p i * f i x) ^ 2) = v * ∑ i, p i ^ 2 := by
  have row (i : ι) : (∑ x, f i x * (∑ j, p j * f j x)) = p i * v := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have rearrange (x : Ω) (j : ι) : f i x * (p j * f j x) = p j * (f i x * f j x) :=
      mul_left_comm _ _ _
    simp_rw [rearrange, ← Finset.mul_sum, cov]
    simp
  calc
    _ = ∑ x, ∑ i, p i * (f i x * (∑ j, p j * f j x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [sq, Finset.sum_mul]
      simp_rw [mul_assoc]
    _ = ∑ i, p i * (p i * v) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, row]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- For the two matrices take m = μ, n = c - μ, v = σ² ∑ pᵢ². -/
theorem spectral_gap (m n v L M : ℝ)
    (hm : 0 < m) (hn : 0 < n) (hv : 0 < v)
    (hL : m ^ 2 + v ≤ L * m) (hM : n ^ 2 + v ≤ M * n) :
    0 < v / m + v / n ∧ m + n + (v / m + v / n) ≤ L + M := by
  have h₁ : v / m ≤ L - m := (div_le_iff₀ hm).2 (by nlinarith only [hL])
  have h₂ : v / n ≤ M - n := (div_le_iff₀ hn).2 (by nlinarith only [hM])
  exact ⟨by positivity, by linarith only [h₁, h₂]⟩

/-- A concrete threshold for exceeding any prescribed nonnegative ratio,
given the upper and lower spectral estimates for the two traces. -/
theorem exceeds_target (a d c g t L M U V K : ℝ)
    (ha : 0 < a) (hg : 0 < g) (ht : 0 ≤ t) (hK : 0 ≤ K)
    (gap : c + g ≤ L + M) (threshold : K * d / a / g ≤ t)
    (upper : V ≤ d * Real.exp (t * c))
    (lower : a * Real.exp (t * (L + M)) ≤ U) (hV : 0 < V) :
    K < U / V := by
  have ht' := (div_le_iff₀ hg).1 threshold
  have hp := (div_le_iff₀ ha).1 ht'
  have hc : K * d < a * Real.exp (t * g) := by
    have h : t * g < Real.exp (t * g) := by linarith [Real.add_one_le_exp (t * g)]
    exact lt_of_le_of_lt hp (by simpa [mul_comm] using mul_lt_mul_of_pos_right h ha)
  apply (lt_div_iff₀ hV).2
  calc
    K * V ≤ K * (d * Real.exp (t * c)) := mul_le_mul_of_nonneg_left upper hK
    _ = K * d * Real.exp (t * c) := by ring
    _ < a * Real.exp (t * g) * Real.exp (t * c) :=
      mul_lt_mul_of_pos_right hc (Real.exp_pos _)
    _ = a * Real.exp (t * (c + g)) := by rw [mul_add, Real.exp_add]; ring
    _ ≤ a * Real.exp (t * (L + M)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left gap ht)) ha.le
    _ ≤ U := lower

end TensorSymmetrization
