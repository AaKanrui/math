import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Two negative real eigenvalues despite a small spectral radius

The family is a strictly positive perturbation of a nilpotent matrix.
At the limit, a determinantal pencil changes sign twice.
-/

open Matrix Filter Topology
namespace MathResearch.PositiveStability

noncomputable section

abbrev Mat := Matrix (Fin 5) (Fin 5) ℝ

def A (e : ℝ) : Mat :=
  !![2*e, e+16, e, e, e;
     e, 2*e, e, e, e;
     e, e, 2*e, e, e;
     e+16, e, e+32, 2*e, e;
     e, e+32, e+16, e, 2*e]

def p (M : Mat) (t : ℝ) : ℝ := (1 - Mᵀ + t • (Mᵀ * M)).det

def B (M : Mat) : Mat := (Mᵀ * M)⁻¹ * (1 - Mᵀ)

/- Keep the column indices of the two Laplace expansions in numeral form. -/
private lemma cast41 (h : 4 ≤ 5) : Fin.castLE h (1 : Fin 4) = 1 := rfl
private lemma cast42 (h : 4 ≤ 5) : Fin.castLE h (2 : Fin 4) = 2 := rfl
private lemma cast31 (h : 3 ≤ 5) : Fin.castLE h (1 : Fin 3) = 1 := rfl
private lemma cast32 (h : 3 ≤ 5) : Fin.castLE h (2 : Fin 3) = 2 := rfl

set_option maxHeartbeats 8000000 in
lemma det_A (e : ℝ) : (A e).det = 2*e^3*(16-e)*(8-3*e) := by
  rw [det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three,
    det_succ_row_zero (n := 3), submatrix_apply]
  norm_num [A, Fin.succAbove, Fin.lt_def, Fin.castAdd, Fin.castSucc, Fin.succ,
    cast41, cast42, cast31, cast32]
  ring

set_option maxHeartbeats 8000000 in
lemma left_endpoint : p (A 0) 0 = 1 := by
  have h : 1 - (A 0)ᵀ = !![1,0,0,-16,0;
      -16,1,0,0,-32; 0,0,1,-32,-16; 0,0,0,1,0; 0,0,0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.one_apply]
  unfold p
  rw [zero_smul, add_zero, h, det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three,
    det_succ_row_zero (n := 3), submatrix_apply]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.castAdd, Fin.castSucc, Fin.succ,
    cast41, cast42, cast31, cast32]

set_option maxHeartbeats 8000000 in
lemma middle_endpoint : p (A 0) (1/256) = -24 := by
  have h : 1 - (A 0)ᵀ + (1/256 : ℝ) • ((A 0)ᵀ * A 0) =
      !![2,0,2,-16,0; -16,6,2,0,-32; 2,2,6,-32,-16;
         0,0,0,1,0; 0,0,0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_succ]
  unfold p
  rw [h, det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three,
    det_succ_row_zero (n := 3), submatrix_apply]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.castAdd, Fin.castSucc, Fin.succ,
    cast41, cast42, cast31, cast32]

set_option maxHeartbeats 8000000 in
lemma right_endpoint : p (A 0) (1/4) = 111297 := by
  have h : 1 - (A 0)ᵀ + (1/4 : ℝ) • ((A 0)ᵀ * A 0) =
      !![65,0,128,-16,0; -16,321,128,0,-32; 128,128,321,-32,-16;
         0,0,0,1,0; 0,0,0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_succ]
  unfold p
  rw [h, det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, det_fin_three,
    det_succ_row_zero (n := 3), submatrix_apply]
  norm_num [Fin.succAbove, Fin.lt_def, Fin.castAdd, Fin.castSucc, Fin.succ,
    cast41, cast42, cast31, cast32]

/-- A weighted maximum principle bounds *all* complex eigenvalues. -/
lemma modulus_lt (M : Mat) (v : Fin 5 → ℝ) (r : ℝ)
    (hM : ∀ i j, 0 < M i j) (hv : ∀ i, 0 < v i)
    (hr : ∀ i, (∑ j, M i j * v j) < r * v i)
    (z : ℂ) (x : Fin 5 → ℂ) (hx : x ≠ 0)
    (hz : ∀ i, (∑ j, (M i j : ℂ) * x j) = z * x i) : ‖z‖ < r := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖x j‖ / v j) Finset.univ_nonempty
  let c := ‖x i‖ / v i
  have hbound (j) : ‖x j‖ ≤ c * v j :=
    (div_le_iff₀ (hv j)).mp (hi j (Finset.mem_univ _))
  have hci : c * v i = ‖x i‖ := div_mul_cancel₀ _ (hv i).ne'
  have hc : 0 < c := by
    by_contra! h
    apply hx
    funext j
    exact norm_le_zero_iff.mp ((hbound j).trans (mul_nonpos_of_nonpos_of_nonneg h (hv j).le))
  have hxi : 0 < ‖x i‖ := hci ▸ mul_pos hc (hv i)
  apply lt_of_mul_lt_mul_right _ hxi.le
  calc
    ‖z‖ * ‖x i‖ = ‖∑ j, (M i j : ℂ) * x j‖ := by rw [hz, norm_mul]
    _ ≤ ∑ j, ‖(M i j : ℂ) * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, c * (M i j * v j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hM i j).le,
        mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (hbound j) (hM i j).le
    _ = c * (∑ j, M i j * v j) := (Finset.mul_sum ..).symm
    _ < c * (r * v i) := mul_lt_mul_of_pos_left (hr i) hc
    _ = r * ‖x i‖ := by rw [mul_left_comm, hci]

/-- The pencil is the translated characteristic determinant times a positive factor. -/
lemma pencil_identity (M : Mat) (h : M.det ≠ 0) (t : ℝ) :
    p M t = M.det ^ 2 * (B M + t • (1 : Mat)).det := by
  have hG : IsUnit (Mᵀ * M).det := by
    rw [det_mul, det_transpose]
    exact IsUnit.mk0 _ (mul_ne_zero h h)
  have hB : Mᵀ * M * (B M + t • (1 : Mat)) = 1 - Mᵀ + t • (Mᵀ * M) := by
    unfold B
    rw [mul_add, ← mul_assoc, Matrix.mul_nonsing_inv _ hG, one_mul, Matrix.mul_smul, mul_one]
  unfold p
  rw [← hB, det_mul, det_mul, det_transpose, pow_two]

/-- A sign reversal gives a negative *real* eigenvalue, not just a root
in the open left half-plane. -/
lemma negative_root (M : Mat) (h : M.det ≠ 0)
    (hl : 0 < p M 0) (hu : p M (1/256) < 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1/256 ∧ (B M + t • (1 : Mat)).det = 0 := by
  have hcont : Continuous (p M) := by
    unfold p
    apply Continuous.matrix_det
    exact continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨t, ⟨ht, ht'⟩, hpt⟩ :=
    intermediate_value_Ioo' (show (0 : ℝ) ≤ 1/256 by norm_num)
      hcont.continuousOn (show 0 ∈ Set.Ioo (p M (1/256)) (p M 0) from ⟨hu,hl⟩)
  rw [pencil_identity M h] at hpt
  exact ⟨t, ht, ht', (mul_eq_zero.mp hpt).resolve_left (pow_ne_zero _ h)⟩

/-- A second sign reversal locates a distinct root. -/
lemma second_root (M : Mat) (h : M.det ≠ 0)
    (hm : p M (1/256) < 0) (hr : 0 < p M (1/4)) :
    ∃ t : ℝ, 1/256 < t ∧ t < 1/4 ∧ (B M + t • (1 : Mat)).det = 0 := by
  have hcont : Continuous (p M) := by
    unfold p
    apply Continuous.matrix_det
    exact continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨t, ⟨ht, ht'⟩, hpt⟩ :=
    intermediate_value_Ioo (show (1/256 : ℝ) ≤ 1/4 by norm_num)
      hcont.continuousOn (show 0 ∈ Set.Ioo (p M (1/256)) (p M (1/4)) from ⟨hm,hr⟩)
  rw [pencil_identity M h] at hpt
  exact ⟨t, ht, ht', (mul_eq_zero.mp hpt).resolve_left (pow_ne_zero _ h)⟩

lemma continuous_Aij (i j : Fin 5) : Continuous fun e => A e i j := by
  fin_cases i <;> fin_cases j <;> simp [A] <;> fun_prop

lemma continuous_p (t : ℝ) : Continuous fun e => p (A e) t := by
  have hA : Continuous A := continuous_matrix continuous_Aij
  apply Continuous.matrix_det
  exact (continuous_const.sub hA.matrix_transpose).add
    (continuous_const.smul (hA.matrix_transpose.matrix_mul hA))

lemma eigenvector_of_det_zero (M : Mat) (t : ℝ) (hdet : (B M + t • (1 : Mat)).det = 0) :
    ∃ x : Fin 5 → ℝ, x ≠ 0 ∧ B M *ᵥ x = (-t) • x := by
  obtain ⟨x, hx, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsm : (t • (1 : Mat)) *ᵥ x = t • x := by
    ext i
    simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [Matrix.add_mulVec, hsm] at heq
  exact ⟨x, hx, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left heq⟩

lemma has_negative_eigenvalue (M : Mat) (h : M.det ≠ 0)
    (hl : 0 < p M 0) (hu : p M (1/256) < 0) :
    ∃ z : ℝ, -1/256 < z ∧ z < 0 ∧ ∃ x : Fin 5 → ℝ, x ≠ 0 ∧ B M *ᵥ x = z • x := by
  obtain ⟨t, ht, ht', hdet⟩ := negative_root M h hl hu
  exact ⟨-t, by linarith, by linarith, eigenvector_of_det_zero M t hdet⟩

lemma has_second_negative_eigenvalue (M : Mat) (h : M.det ≠ 0)
    (hm : p M (1/256) < 0) (hr : 0 < p M (1/4)) :
    ∃ z : ℝ, -1/4 < z ∧ z < -1/256 ∧ ∃ x : Fin 5 → ℝ, x ≠ 0 ∧ B M *ᵥ x = z • x := by
  obtain ⟨t, ht, ht', hdet⟩ := second_root M h hm hr
  exact ⟨-t, by linarith, by linarith, eigenvector_of_det_zero M t hdet⟩

/-- A positive weight vector with strictly positive slack even for small radii. -/
lemma weights (r : ℝ) (hr : 0 < r) :
    ∃ v : Fin 5 → ℝ, (∀ i, 0 < v i) ∧ ∀ i, (∑ j, A 0 i j * v j) < r * v i := by
  refine ⟨![1 + 16/r, 1, 1, 1 + (16*(1 + 16/r)+32)/r, 1 + 48/r], ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> positivity
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_succ, A] <;>
      first
      | exact hr
      | (field_simp; nlinarith [sq_pos_of_pos hr])
      | (have h : r * (1 + (16 * (1 + 16 / r) + 32) / r) =
                    16 * (1 + 16 / r) + 32 + r := by
            field_simp [hr.ne']
            ring
         rw [h]
         exact lt_add_of_pos_right _ hr)

/-- At threshold s = 1, every positive radius bound is compatible with
two distinct negative real eigenvalues of B. The hypotheses on z and x
are the coordinate form of the complex eigenvalue equation for M. -/
theorem counterexample (r : ℝ) (hr : 0 < r) :
    ∃ M : Mat, (∀ i j, 0 < M i j) ∧ M.det ≠ 0 ∧
      (∀ (z : ℂ) (x : Fin 5 → ℂ), x ≠ 0 →
        (∀ i, (∑ j, (M i j : ℂ) * x j) = z * x i) → ‖z‖ < r) ∧
      (∃ z : ℝ, -1/256 < z ∧ z < 0 ∧ ∃ x : Fin 5 → ℝ, x ≠ 0 ∧ B M *ᵥ x = z • x) ∧
      (∃ z : ℝ, -1/4 < z ∧ z < -1/256 ∧ ∃ x : Fin 5 → ℝ, x ≠ 0 ∧ B M *ᵥ x = z • x) := by
  obtain ⟨v, hv, hr0⟩ := weights r hr
  have hb : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ i, (∑ j, A e i j * v j) < r * v i := by
    rw [Filter.eventually_all]
    intro i
    have hc : Continuous fun e => ∑ j, A e i j * v j :=
      continuous_finset_sum _ fun j _ => (continuous_Aij i j).mul continuous_const
    exact hc.continuousAt.eventually (eventually_lt_nhds (hr0 i))
  have hl : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < p (A e) 0 :=
    (continuous_p 0).continuousAt.eventually
      (eventually_gt_nhds (show 0 < p (A 0) 0 by rw [left_endpoint]; norm_num))
  have hu : ∀ᶠ e in 𝓝 (0 : ℝ), p (A e) (1/256) < 0 :=
    (continuous_p (1/256)).continuousAt.eventually
      (eventually_lt_nhds (show p (A 0) (1/256) < 0 by rw [middle_endpoint]; norm_num))
  have hw : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < p (A e) (1/4) :=
    (continuous_p (1/4)).continuousAt.eventually
      (eventually_gt_nhds (show 0 < p (A 0) (1/4) by rw [right_endpoint]; norm_num))
  have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, hp, hsmall, hbound, hleft, hmiddle, hright⟩ :=
    (he.and (((eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).and
      (hb.and (hl.and (hu.and hw)))).filter_mono nhdsWithin_le_nhds)).exists
  have hpos : ∀ i j, 0 < A e i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [A] <;> linarith
  have hdet : (A e).det ≠ 0 := by
    rw [det_A]
    have : 0 < 16-e := by linarith
    have : 0 < 8-3*e := by linarith
    positivity
  exact ⟨A e, hpos, hdet, modulus_lt (A e) v r hpos hv hbound,
    has_negative_eigenvalue (A e) hdet hleft hmiddle,
    has_second_negative_eigenvalue (A e) hdet hmiddle hright⟩

/-- The matrix from the question at an arbitrary threshold. -/
def Bs (s : ℝ) (M : Mat) : Mat := (Mᵀ * M)⁻¹ * (s • (1 : Mat) - Mᵀ)

lemma rescale (M : Mat) (h : M.det ≠ 0) (s : ℝ) (hs : 0 < s) :
    Bs s (s • M) = s⁻¹ • B M := by
  have hG : IsUnit (Mᵀ * M).det := by
    rw [det_mul, det_transpose]
    exact IsUnit.mk0 _ (mul_ne_zero h h)
  have hD : (s • M).det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hs.ne') h
  have hG' : IsUnit ((s • M)ᵀ * (s • M)).det := by
    rw [det_mul, det_transpose]
    exact IsUnit.mk0 _ (mul_ne_zero hD hD)
  have he : ((s • M)ᵀ * (s • M)) * (s⁻¹ • B M) = s • (1 : Mat) - (s • M)ᵀ := by
    rw [transpose_smul, Matrix.smul_mul s Mᵀ (s • M), Matrix.mul_smul Mᵀ s M,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ hs.ne']
    unfold B
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hG, smul_sub]
  unfold Bs
  rw [← he, Matrix.nonsing_inv_mul_cancel_left _ _ hG']

/-- For any prescribed threshold, the normalized spectral radius is arbitrarily
small, yet two distinct real eigenvalues of the output are strictly negative. -/
theorem counterexample_at_threshold (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    ∃ M : Mat, (∀ i j, 0 < M i j) ∧ M.det ≠ 0 ∧
      (∀ (z : ℂ) (x : Fin 5 → ℂ), x ≠ 0 →
        (∀ i, (∑ j, (M i j : ℂ) * x j) = z * x i) → ‖z‖ / s < min r 1) ∧
      (∃ z : ℝ, -1/256 < s*z ∧ s*z < 0 ∧ ∃ x : Fin 5 → ℝ, x ≠ 0 ∧ Bs s M *ᵥ x = z • x) ∧
      (∃ z : ℝ, -1/4 < s*z ∧ s*z < -1/256 ∧ ∃ x : Fin 5 → ℝ, x ≠ 0 ∧ Bs s M *ᵥ x = z • x) := by
  obtain ⟨M,hM,hD,hR,⟨z,hz,hz',x,hx,hBx⟩,⟨w,hw,hw',y,hy,hBy⟩⟩ :=
    counterexample (min r 1) (lt_min hr one_pos)
  refine ⟨s • M, fun i j => mul_pos hs (hM i j), ?_, ?_, ?_, ?_⟩
  · rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ hs.ne') hD
  · intro u v hv huv
    have cs : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have he (i) : (∑ j, (M i j : ℂ) * v j) = (u / (s : ℂ)) * v i := by
      rw [div_mul_eq_mul_div, eq_div_iff cs, mul_comm, Finset.mul_sum, ← huv]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    simpa only [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le] using
      hR (u / (s : ℂ)) v hv he
  · refine ⟨s⁻¹*z, ?_, ?_, x, hx, ?_⟩
    · rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    · rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    · rw [rescale M hD s hs, Matrix.smul_mulVec_assoc, hBx, smul_smul]
  · refine ⟨s⁻¹*w, ?_, ?_, y, hy, ?_⟩
    · rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    · rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    · rw [rescale M hD s hs, Matrix.smul_mulVec_assoc, hBy, smul_smul]

end
end MathResearch.PositiveStability

