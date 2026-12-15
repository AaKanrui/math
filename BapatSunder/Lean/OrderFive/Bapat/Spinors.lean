import Bapat.Reduction
import Bapat.Polarization

/-! # Fourth moments, normalization and the Pauli coordinates -/

open scoped Matrix ComplexOrder

namespace Bapat

theorem fourth_moment_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {p : ℝ} (hp : 0 ≤ p) (hM : M.PosSemidef)
    (he : ∃ x : Fin n → ℂ, x ≠ 0 ∧ M.mulVec x = (p:ℂ) • x)
    (ht : (M ^ 4).trace.re ≤ 2*p^4) :
    ((p:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M).PosSemidef := by
  classical
  obtain ⟨x, hx0, hxM⟩ := he
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let lam : Fin n → ℝ := hM.1.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (lam i : ℂ))
  have hspec : M = U * D * star U := by
    simpa [U, D, lam] using hM.1.spectral_theorem
  have hUL : star U * U = 1 := by
    simpa [U] using unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hUR : U * star U = 1 := by
    simpa [U] using unitary.coe_mul_star_self hM.1.eigenvectorUnitary

  -- `p` occurs among the eigenvalues.
  have hy_ne : (star U) *ᵥ x ≠ 0 := by
    intro hy
    apply hx0
    calc x = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (U * star U) *ᵥ x := by rw [hUR]
      _ = U *ᵥ ((star U) *ᵥ x) := (Matrix.mulVec_mulVec x U (star U)).symm
      _ = U *ᵥ 0 := by rw [hy]
      _ = 0 := by simp
  have hD_y : D *ᵥ ((star U) *ᵥ x) = (p : ℂ) • ((star U) *ᵥ x) := by
    calc D *ᵥ ((star U) *ᵥ x)
        = (D * star U) *ᵥ x := Matrix.mulVec_mulVec x D (star U)
      _ = (star U * (U * D * star U)) *ᵥ x := by
          rw [show star U * (U * D * star U) = D * star U from by
            calc star U * (U * D * star U)
                = (star U * U) * (D * star U) := by noncomm_ring
              _ = D * star U := by rw [hUL, Matrix.one_mul]]
      _ = (star U * M) *ᵥ x := by rw [hspec]
      _ = (star U) *ᵥ (M *ᵥ x) := (Matrix.mulVec_mulVec x (star U) M).symm
      _ = (p : ℂ) • ((star U) *ᵥ x) := by rw [hxM, Matrix.mulVec_smul]
  have hex : ∃ j, ((star U) *ᵥ x) j ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy_ne
    exact ⟨j, by simpa using hj⟩
  obtain ⟨j, hj⟩ := hex
  have hcoord : ((D *ᵥ ((star U) *ᵥ x)) j) =
      ((p : ℂ) • ((star U) *ᵥ x)) j := by
    rw [hD_y]
  simp only [D, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcoord
  have hlamj : lam j = p := by
    have hc : ((lam j : ℝ) : ℂ) = (p : ℂ) := mul_right_cancel₀ hj hcoord
    exact_mod_cast hc

  -- Trace of the fourth power is the sum of fourth powers of eigenvalues.
  have hpow : ∀ k : ℕ, (U * D * star U) ^ k = U * D ^ k * star U := by
    intro k
    induction k with
    | zero => simp [hUR]
    | succ k ih =>
        change (U * D * star U) ^ k * (U * D * star U) = U * D ^ (k + 1) * star U
        calc (U * D * star U) ^ k * (U * D * star U)
            = (U * D ^ k * star U) * (U * D * star U) := by rw [ih]
          _ = U * D ^ k * (star U * U) * D * star U := by noncomm_ring
          _ = U * D ^ k * 1 * D * star U := by rw [hUL]
          _ = U * (D ^ k * D) * star U := by noncomm_ring
          _ = U * D ^ (k + 1) * star U := by rw [pow_succ]
  have hM4 : M ^ 4 = U * D ^ 4 * star U := by
    rw [hspec]
    exact hpow 4
  have htrace : (M ^ 4).trace = ∑ i, (lam i : ℂ) ^ 4 := by
    rw [hM4]
    calc (U * D ^ 4 * star U).trace
        = (star U * U * D ^ 4).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = (D ^ 4).trace := by rw [hUL, Matrix.one_mul]
      _ = ∑ i, (lam i : ℂ) ^ 4 := by
            dsimp only [D]
            rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
            simp
  have htrace_re : (M ^ 4).trace.re = ∑ i, lam i ^ 4 := by
    rw [htrace]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hsum : ∑ i, lam i ^ 4 ≤ 2 * p ^ 4 := by
    simpa [htrace_re] using ht

  -- Every eigenvalue is at most `p`.
  have hnonneg : ∀ i, 0 ≤ lam i := by
    intro i
    simpa [lam] using hM.eigenvalues_nonneg i
  have hle : ∀ i, lam i ≤ p := by
    intro i
    by_cases hij : i = j
    · subst hij
      rw [hlamj]
    · have hjmem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨fun h => hij h.symm, Finset.mem_univ j⟩
      have hdecomp : ∑ k : Fin n, lam k ^ 4
          = lam i ^ 4 + lam j ^ 4
            + ∑ k ∈ (Finset.univ.erase i).erase j, lam k ^ 4 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        rw [← Finset.add_sum_erase _ _ hjmem]
        ring
      have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, lam k ^ 4 :=
        Finset.sum_nonneg fun k _ => pow_nonneg (hnonneg k) 4
      have hpair : lam i ^ 4 + lam j ^ 4 ≤ ∑ k, lam k ^ 4 := by
        rw [hdecomp]
        exact le_add_of_nonneg_right hrest
      have hpair' : lam i ^ 4 + p ^ 4 ≤ ∑ k, lam k ^ 4 := by
        simpa [hlamj] using hpair
      have hp4 : lam i ^ 4 + p ^ 4 ≤ 2 * p ^ 4 := le_trans hpair' hsum
      have hpowle : lam i ^ 4 ≤ p ^ 4 := by linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) hp hpowle

  -- Diagonalize `p • 1 - M`.
  let E : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i => (p : ℂ) - (lam i : ℂ))
  have hE_nonneg : ∀ i, 0 ≤ (p : ℂ) - (lam i : ℂ) := by
    intro i
    have hsub : 0 ≤ p - lam i := sub_nonneg.mpr (hle i)
    have hcast : (p : ℂ) - (lam i : ℂ) = ((p - lam i : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact_mod_cast hsub
  have hE_psd : E.PosSemidef := by
    dsimp only [E]
    exact Matrix.posSemidef_diagonal_iff.mpr hE_nonneg
  have hEeq : E = (p : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - D := by
    simp [E, D, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
  have hP : U * ((p : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) * star U =
      (p : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [hUR]
  have hEq : (p : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - M = U * E * star U := by
    conv_lhs => rw [← hP]
    rw [hspec, hEeq]
    noncomm_ring
  have hconj : (U * E * star U).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using
      hE_psd.mul_mul_conjTranspose_same U
  rw [hEq]
  exact hconj

#print axioms fourth_moment_bound

end Bapat

open Finset Polynomial Topology Filter Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder

noncomputable section
namespace Bapat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Units (u : ι → Fin 2 → ℂ) : Prop := ∀ i, gram u i i = 1

omit [DecidableEq ι] [Fintype ι] in
theorem Units.ne_zero {u : ι → Fin 2 → ℂ} (h : Units u) (i : ι) : u i ≠ 0 := by
  intro hz
  have he := h i
  simp [gram,hz] at he

omit [DecidableEq ι] [Fintype ι] in
theorem gram_scale (u : ι → Fin 2 → ℂ) (d : ι → ℂ) (i j : ι) :
    gram (fun k => d k • u k) i j = (star (d i) * d j) * gram u i j := by
  change star (d i • u i) ⬝ᵥ (d j • u j) = (star (d i) * d j) * (star (u i) ⬝ᵥ u j)
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_assoc]

omit [DecidableEq ι] [Fintype ι] in
theorem normalize_exists {u : ι → Fin 2 → ℂ} (hu : ∀ i, u i ≠ 0) :
    ∃ d : ι → ℂ, (∀ i, d i ≠ 0) ∧ Units (fun i => d i • u i) := by
  let r : ι → ℝ := fun i => (gram u i i).re
  have hp (i : ι) : 0 < (gram u i i) := dotProduct_star_self_pos_iff.mpr (hu i)
  have hr (i : ι) : 0 < r i := (Complex.pos_iff.mp (hp i)).1
  have he (i : ι) : (r i : ℂ) = gram u i i :=
    Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (hp i)).2.symm)
  refine ⟨fun i => ((Real.sqrt (r i) : ℝ) : ℂ)⁻¹, ?_, ?_⟩
  · intro i
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hr i)).ne')
  · intro i
    rw [gram_scale, ← he, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      ← mul_inv, ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt (hr i).le]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hr i).ne')

def scaleFactor (d : ι → ℂ) : ℂ := (∏ i, star (d i)) * (∏ i, d i)

omit [DecidableEq ι] in
theorem scaleFactor_ne_zero {d : ι → ℂ} (hd : ∀ i, d i ≠ 0) : scaleFactor d ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => star_ne_zero.mpr (hd i))
    (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)

omit [DecidableEq ι] in
theorem products_scale (u : ι → Fin 2 → ℂ) (d : ι → ℂ) (σ : Perm ι) :
    (∏ k, gram (fun i => d i • u i) (σ k) k) =
      scaleFactor d * ∏ k, gram u (σ k) k := by
  simp only [gram_scale, Finset.prod_mul_distrib, scaleFactor,
    Equiv.prod_comp σ (fun i => star (d i))]

theorem permanent_scale (u : ι → Fin 2 → ℂ) (d : ι → ℂ) :
    (gram (fun i => d i • u i)).permanent =
      scaleFactor d * (gram u).permanent := by
  simp only [Matrix.permanent, products_scale, Finset.mul_sum]

theorem F_scale (u : ι → Fin 2 → ℂ) (d : ι → ℂ) :
    F (gram (fun i => d i • u i)) = scaleFactor d • F (gram u) := by
  ext i j
  simp only [F_apply, products_scale, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_ite, mul_zero]

def tr2 (x : Two) := x 0 0 + x 1 1

def pair2 (x y : Two) := (x 0 0 - x 1 1) * (y 0 0 - y 1 1) +
  2 * (x 1 0 * y 0 1 + x 0 1 * y 1 0)

theorem tr2_add (x y : Two) : tr2 (x+y) = tr2 x + tr2 y := by
  simp only [tr2, Pi.add_apply]
  ring

theorem tr2_smul (c : ℂ) (x : Two) : tr2 (c • x) = c * tr2 x := by
  simp [tr2, mul_add]

theorem pair2_add_left (x y z : Two) : pair2 (x+y) z = pair2 x z + pair2 y z := by
  simp only [pair2, Pi.add_apply]
  ring

theorem pair2_add_right (x y z : Two) : pair2 x (y+z) = pair2 x y + pair2 x z := by
  simp only [pair2, Pi.add_apply]
  ring

theorem pair2_smul_left (x y : Two) (c : ℂ) : pair2 (c • x) y = c * pair2 x y := by
  simp [pair2]
  ring

theorem pair2_smul_right (x y : Two) (c : ℂ) : pair2 x (c • y) = c * pair2 x y := by
  simp [pair2]
  ring

theorem pair2_comm (x y : Two) : pair2 x y = pair2 y x := by
  unfold pair2
  ring

/-- Projection expressed without matrix notation, compatible with the
two-coordinate contraction and its polarization. -/
def p2 (x : Fin 2 → ℂ) : Two := outer2 x x
def p2mul (x y : Fin 2 → ℂ) : Two := (star x ⬝ᵥ y) • outer2 x y

omit [Fintype ι] [DecidableEq ι] in
theorem p2_tr {u : ι → Fin 2 → ℂ} (hu : Units u) (i : ι) : tr2 (p2 (u i)) = 1 := by
  have h := hu i
  simpa only [tr2,p2,outer2,gram,Matrix.of_apply,Fin.sum_univ_two,mul_comm] using h

theorem expand_smul_one (M : ι → Two) (i : ι) (c : ℂ) :
    expand2 (Function.update M i (c • M i)) = c * expand2 M := by
  have h := (expandForm ι).map_update_smul M i c (M i)
  rw [Function.update_eq_self] at h
  exact h

theorem expand_smul_if (M : ι → Two) (p : ι → Prop) [DecidablePred p] (c : ℂ)
    (hp : ∃! i, p i) : expand2 (fun i => if p i then c • M i else M i) = c * expand2 M := by
  obtain ⟨i,hi,he⟩ := hp
  rw [← expand_smul_one M i c]
  congr 1
  funext j
  by_cases h : p j
  · rw [he j h]
    simp [hi]
  · exact (if_neg h).trans (Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)
      _ _).symm

abbrev R3 := Fin 3 → ℝ

def bloch (u : Fin 2 → ℂ) : R3 :=
  ![2*(star (u 0) * u 1).re, 2*(star (u 0) * u 1).im,
    Complex.normSq (u 0) - Complex.normSq (u 1)]

def dot3 (r s : R3) : ℝ := r 0*s 0 + r 1*s 1 + r 2*s 2

def vol3 (r s t : R3) : ℝ :=
  r 0*(s 1*t 2-s 2*t 1) + r 1*(s 2*t 0-s 0*t 2) + r 2*(s 0*t 1-s 1*t 0)

def pauli (a : ℂ) (r : R3) : Two :=
  ![![(a+r 2)/2, (r 0-Complex.I*r 1)/2], ![(r 0+Complex.I*r 1)/2,(a-r 2)/2]]

def compose2 (x y : Two) : Two :=
  fun i j => x i 0 * y 0 j + x i 1 * y 1 j

theorem p2_eq_pauli (x : Fin 2 → ℂ) :
    p2 x = pauli (tr2 (p2 x)) (bloch x) := by
  funext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [p2,outer2,pauli,tr2,bloch,Complex.star_def,Complex.normSq_apply,
      Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

theorem p2mul_eq (x y : Fin 2 → ℂ) : p2mul x y = compose2 (p2 x) (p2 y) := by
  funext i j
  simp [p2,p2mul,outer2,compose2,dotProduct,Fin.sum_univ_two]
  ring

theorem dot_pauli (r s : R3) :
    pair2 (pauli 1 r) (pauli 1 s) = (dot3 r s : ℂ) := by
  apply Complex.ext <;> simp [pair2,pauli,dot3] <;> ring

theorem tr_pauli (r s : R3) :
    tr2 (compose2 (pauli 1 r) (pauli 1 s)) = (1 + (dot3 r s : ℂ)) / 2 := by
  apply Complex.ext <;> simp [tr2,compose2,pauli,dot3] <;> ring

theorem triple_pauli (r s t : R3) :
    pair2 (compose2 (pauli 1 r) (pauli 1 s)) (pauli 1 t) =
      ((dot3 r t : ℂ) + dot3 s t + Complex.I * vol3 r s t) / 2 := by
  apply Complex.ext <;> simp [pair2,compose2,pauli,dot3,vol3] <;> ring

theorem pauli_squared (u : Fin 2 → ℂ) :
    pair2 (p2 u) (p2 u) = tr2 (p2 u)^2 := by
  unfold pair2 p2 tr2 outer2
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem Units.pauli {u : ι → Fin 2 → ℂ} (hu : Units u) (i : ι) :
    p2 (u i) = Bapat.pauli 1 (bloch (u i)) := by
  exact (p2_eq_pauli _).trans (by rw [p2_tr hu i])

omit [Fintype ι] [DecidableEq ι] in
theorem Units.bloch_unit {u : ι → Fin 2 → ℂ} (hu : Units u) (i : ι) :
    dot3 (bloch (u i)) (bloch (u i)) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_pauli, ← hu.pauli i, pauli_squared, p2_tr hu]
  simp

end Bapat
end
