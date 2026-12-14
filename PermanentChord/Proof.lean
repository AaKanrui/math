import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Permanent

/-! # A permanent inequality along every real positive semidefinite increment.

The double permutation sum is a weighted sum of squares. We prove the
Lih–Wang inequality for the PSD case without any entrywise sign restriction,
including independent row and column relabeling.
-/
namespace Research.Permanent
open Finset Matrix Equiv
noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

def gram (V : K → I → ℝ) (w : K → ℝ) : Matrix I I ℝ :=
  Matrix.of (fun i j => ∑ k, w k * V k i * V k j)

def feature (V : K → I → ℝ) (f : I → K) (σ : Perm I) := ∏ i, V (f i) (σ i)

private theorem perm_sum (M : Matrix I I ℝ) (τ : Perm I) :
    ∑ σ : Perm I, ∏ i, M (σ i) (τ i) = M.permanent := by
  exact Matrix.permanent_permute_rows τ M

private theorem pair_sum (V : K → I → ℝ) (w : K → ℝ) (σ τ : Perm I) :
    ∏ i, gram V w (σ i) (τ i) =
    ∑ f : I → K, (∏ i, w (f i)) * feature V f σ * feature V f τ := by
  simp only [gram, Matrix.of_apply, Fintype.prod_sum, prod_mul_distrib, feature]

theorem sum_of_squares (V : K → I → ℝ) (w : K → ℝ) :
    (Fintype.card (Perm I) : ℝ) * (gram V w).permanent =
      ∑ f : I → K, (∏ i, w (f i)) * (∑ σ : Perm I, feature V f σ)^2 := by
  calc
    _ = ∑ τ : Perm I, ∑ σ : Perm I, ∏ i, gram V w (σ i) (τ i) := by
      simp only [perm_sum, sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ τ : Perm I, ∑ f : I → K, ∑ σ : Perm I,
        (∏ i, w (f i)) * feature V f σ * feature V f τ := by
      apply sum_congr rfl
      intro τ _
      simp_rw [pair_sum]
      exact sum_comm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro f _
      simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]

def coeff (t : ℝ) : I ⊕ I → ℝ
  | .inl _ => 1
  | .inr _ => t

omit [Fintype I] in
private theorem coeff_chord (f : I → I ⊕ I) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (s : Finset I) :
    ∏ i ∈ s, coeff t (f i) ≤
      (1-t) * (∏ i ∈ s, coeff 0 (f i)) + t * (∏ i ∈ s, coeff 1 (f i)) := by
  have hone (x : I ⊕ I) : coeff 1 x = 1 := by cases x <;> rfl
  simp only [hone, prod_const_one, mul_one]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    cases h : f i with
    | inl j => simpa only [coeff, one_mul] using ih
    | inr j =>
      simp only [coeff, zero_mul, mul_zero, zero_add]
      have hle : ∏ a ∈ s, coeff t (f a) ≤ 1 := by
        apply prod_le_one
        · intro a _
          cases f a <;> simp [coeff, ht]
        · intro a _
          cases f a <;> simp [coeff, ht']
      exact mul_le_of_le_one_right ht hle

theorem gram_chord (V : I ⊕ I → I → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (gram V (coeff t)).permanent ≤
      (1-t)*(gram V (coeff 0)).permanent + t*(gram V (coeff 1)).permanent := by
  have hpos : 0 < (Fintype.card (Perm I) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_add, mul_left_comm _ (1-t), mul_left_comm _ t, sum_of_squares,
    sum_of_squares, sum_of_squares, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro f _
  rw [← mul_assoc (1-t), ← mul_assoc t, ← add_mul]
  exact mul_le_mul_of_nonneg_right (coeff_chord f ht ht' _) (sq_nonneg _)

def combined (A B : Matrix I I ℝ) : I ⊕ I → I → ℝ := Sum.elim A B

omit [DecidableEq I] in
theorem gram_combined (A B : Matrix I I ℝ) (t : ℝ) :
    gram (combined A B) (coeff t) = Aᴴ * A + t • (Bᴴ * B) := by
  ext i j
  simp only [gram, Matrix.of_apply, Fintype.sum_sum_type, combined, Sum.elim_inl, Sum.elim_inr,
    coeff, one_mul, add_apply, smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply,
    star_trivial, Finset.mul_sum, mul_assoc]

/-- No nonnegativity of the entries, row/column sums, or commutation is needed. -/
theorem psd_chord {A B : Matrix I I ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (A + t • B).permanent ≤ (1-t)*A.permanent + t*(A+B).permanent := by
  obtain ⟨X,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  obtain ⟨Y,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hB
  simpa only [gram_combined, zero_smul, add_zero, one_smul] using
    gram_chord (combined X Y) ht ht'

def J (I : Type) [Fintype I] : Matrix I I ℝ :=
  Matrix.of (fun _ _ => (Fintype.card I : ℝ)⁻¹)

variable [Nonempty I]

omit [DecidableEq I] in
private theorem idempotent : J I * J I = J I := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  ext i j
  simp only [Matrix.mul_apply, J, of_apply, sum_const, card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

omit [DecidableEq I] [Nonempty I] in
private theorem self_adjoint : (J I)ᴴ = J I := by
  ext i j
  simp [J]

omit [DecidableEq I] in
theorem uniform_psd : (J I).PosSemidef := by
  apply Matrix.posSemidef_iff_eq_transpose_mul_self.mpr
  exact ⟨J I, by rw [self_adjoint, idempotent]⟩

theorem centered_psd {A : Matrix I I ℝ} (ha : A.PosSemidef)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1) :
    (A - J I).PosSemidef := by
  have h₁ : A * J I = J I := by
    ext i j
    simp only [Matrix.mul_apply, J, of_apply, ← Finset.sum_mul, hr, one_mul]
  have h₂ : J I * A = J I := by
    ext i j
    simp only [Matrix.mul_apply, J, of_apply, ← Finset.mul_sum, hc, mul_one]
  have u := ha.conjTranspose_mul_mul_same (1 - J I)
  rw [conjTranspose_sub, conjTranspose_one, self_adjoint, Matrix.sub_mul, Matrix.one_mul, h₂,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h₁, idempotent, sub_self, sub_zero] at u
  exact u

theorem lih_wang {A : Matrix I I ℝ} (ha : A.PosSemidef)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (t • J I + (1-t) • A).permanent ≤
      t*(J I).permanent + (1-t)*A.permanent := by
  have hu := psd_chord uniform_psd (centered_psd ha hr hc)
    (sub_nonneg.mpr ht') (sub_le_self 1 ht)
  have he : J I + (1-t) • (A-J I) = t • J I + (1-t) • A := by
    ext i j
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
    ring
  rwa [he, sub_sub_cancel, add_sub_cancel] at hu

omit [Nonempty I] in
private theorem permanent_relabel (M : Matrix I I ℝ) (σ τ : Perm I) :
    (M.submatrix σ τ).permanent = M.permanent := by
  exact (Matrix.permanent_permute_rows τ (M.submatrix σ id)).trans
    (Matrix.permanent_permute_cols σ M)

/-- If row and column permutations make A PSD then the same bound holds. -/
theorem lih_wang_relabel {A : Matrix I I ℝ} (σ τ : Perm I)
    (ha : (A.submatrix σ τ).PosSemidef)
    (hr : ∀ i, ∑ j, A i j = 1) (hc : ∀ j, ∑ i, A i j = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (t • J I + (1-t) • A).permanent ≤
      t*(J I).permanent + (1-t)*A.permanent := by
  have hrr (i : I) : ∑ j, A.submatrix σ τ i j = 1 :=
    (Equiv.sum_comp τ (fun j => A (σ i) j)).trans (hr (σ i))
  have hcc (j : I) : ∑ i, A.submatrix σ τ i j = 1 :=
    (Equiv.sum_comp σ (fun i => A i (τ j))).trans (hc (τ j))
  have h := lih_wang ha hrr hcc ht ht'
  rw [permanent_relabel] at h
  rw [← permanent_relabel (t • J I + (1-t) • A) σ τ]
  exact h

#print axioms sum_of_squares
#print axioms psd_chord
#print axioms lih_wang_relabel
end
end Research.Permanent

/-!
# Sharp parameter boundary on the negative permutation ray in order three

This recovers the classical obstruction to extending the Lih–Wang inequality
below one half of the weight on the flat matrix. It is a direct computation
with the actual permanent. See the note for the convention on parameters.
-/
namespace MathResearch.PermanentBoundary
open Finset

private abbrev e01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev e02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
private abbrev e12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private def perms : Finset (Equiv.Perm (Fin 3)) :=
  {1, e01, e02, e12, e01 * e12, e12 * e01}

private theorem perms_complete : (univ : Finset (Equiv.Perm (Fin 3))) = perms := by
  apply (eq_of_subset_of_card_le (subset_univ perms) ?_).symm
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

noncomputable def ray (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = j then (1 + 2*s)/3 else (1-s)/3

theorem permanent_ray (s : ℝ) :
    (ray s).permanent = 2/9 + s^2/3 + 4*s^3/9 := by
  rw [Matrix.permanent, perms_complete]
  unfold perms
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp (config := { decide := true }) [Fin.prod_univ_succ, ray, Equiv.Perm.one_apply, Equiv.Perm.mul_apply,
    e01, e02, e12, Equiv.swap_apply_def]
  ring

theorem ray_segment (s u : ℝ) : ray (u*s) = (1-u) • ray 0 + u • ray s := by
  ext i j
  by_cases h : i = j <;> simp [ray, h] <;> ring

theorem ray_rows (s : ℝ) (i : Fin 3) : ∑ j, ray s i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_succ, ray] <;> ring

theorem ray_columns (s : ℝ) (j : Fin 3) : ∑ i, ray s i j = 1 := by
  fin_cases j <;> simp [Fin.sum_univ_succ, ray] <;> ring

theorem ray_nonnegative (s : ℝ) (hs₀ : -(1/2) ≤ s) (hs₁ : s ≤ 1)
    (i j : Fin 3) : 0 ≤ ray s i j := by
  by_cases h : i = j <;> simp [ray, h] <;> linarith

theorem chord_gap (s u : ℝ) :
    (1-u) * (ray 0).permanent + u * (ray s).permanent - (ray (u*s)).permanent =
      u*(1-u)*s^2*(3+4*(1+u)*s)/9 := by
  simp only [permanent_ray]
  ring

theorem ray_bound (s u : ℝ) (hs : -(1/2) ≤ s) (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1/2) :
    (ray (u*s)).permanent ≤ (1-u) * (ray 0).permanent + u * (ray s).permanent := by
  apply sub_nonneg.mp
  rw [chord_gap]
  have h₁ : 0 ≤ 1+u := by linarith
  have h₂ := mul_le_mul_of_nonneg_left hs h₁
  have h₃ : 0 ≤ 3+4*(1+u)*s := by linarith
  have h₄ : 0 ≤ 1-u := by linarith
  positivity

theorem sharp_interval (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) :
    (ray (u*(-(1/2)))).permanent ≤
      (1-u) * (ray 0).permanent + u * (ray (-(1/2))).permanent ↔ u ≤ 1/2 := by
  rw [← sub_nonneg, chord_gap]
  have h : 0 < u*(1-u)*(-(1/2) : ℝ)^2 := by
    have h' : 0 < 1-u := by linarith
    positivity
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 9), zero_mul,
    mul_nonneg_iff_of_pos_left h]
  constructor <;> intro h' <;> linarith

/-- The exact condition for the chord to dominate at every point of the ray.
In particular some indefinite, nonconvex rays still obey this chord bound. -/
theorem full_chord_iff (s : ℝ) :
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      (ray (u*s)).permanent ≤ (1-u) * (ray 0).permanent + u * (ray s).permanent) ↔
    -(3/8) ≤ s := by
  constructor
  · intro h
    by_contra! hs
    have hs' : s < 0 := by linarith
    let u := -(3/8 : ℝ)/s
    have hu₀ : 0 < u := div_pos_of_neg_of_neg (by norm_num) hs'
    have hu₁ : u < 1 := by
      dsimp [u]
      apply (div_lt_iff_of_neg hs').2
      simpa using hs
    have htest := sub_nonneg.mpr (h u ⟨hu₀.le, hu₁.le⟩)
    rw [chord_gap] at htest
    have hprod : 0 < u*(1-u)*s^2 := by
      have h' : 0 < 1-u := by linarith
      have h'' : s ≠ 0 := ne_of_lt hs'
      positivity
    rw [le_div_iff₀ (by norm_num : (0 : ℝ)<9), zero_mul,
      mul_nonneg_iff_of_pos_left hprod] at htest
    have hus : u*s = -(3/8 : ℝ) := div_mul_cancel₀ _ (ne_of_lt hs')
    nlinarith
  · intro hs u hu
    have hu₀ : 0 ≤ u := hu.1
    have hu₁ : u ≤ 1 := hu.2
    apply sub_nonneg.mp
    rw [chord_gap]
    have h₁ : 0 ≤ 1+u := by linarith
    have h₂ := mul_le_mul_of_nonneg_left hs h₁
    have h₃ : 0 ≤ 3+4*(1+u)*s := by linarith
    have h₄ : 0 ≤ 1-u := by linarith
    positivity

/-- At s = -1/3 the chord bound is valid globally by `full_chord_iff`,
but the permanent along the ray is not convex, by the midpoint test. -/
theorem chord_without_convexity :
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun u => (ray (u*(-(1/3)))).permanent) := by
  rintro ⟨_, hc⟩
  have h := hc (x := (3/4 : ℝ)) (y := 1)
    (by constructor <;> norm_num) (by constructor <;> norm_num)
    (a := (1/2 : ℝ)) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [permanent_ray, smul_eq_mul] at h


/-- The zero parameter is the same flat matrix as in the dimension-free result. -/
theorem ray_zero : ray 0 = Research.Permanent.J (Fin 3) := by
  ext i j
  by_cases h : i = j <;> norm_num [ray, Research.Permanent.J, h, one_div]

/-- Simultaneous validity for all stochastic endpoints on this ray.
The parameter is the weight on the non-flat endpoint, not on J. -/
theorem uniform_ray_iff (u : ℝ) (hu₀ : 0 < u) (hu₁ : u < 1) :
    (∀ s ∈ Set.Icc (-(1/2) : ℝ) 1,
      ((1-u) • Research.Permanent.J (Fin 3) + u • ray s).permanent ≤
       (1-u) * (Research.Permanent.J (Fin 3)).permanent + u * (ray s).permanent) ↔
    u ≤ 1/2 := by
  rw [← ray_zero]
  constructor
  · intro h
    have ht := h (-(1/2)) ⟨le_rfl, by norm_num⟩
    rw [← ray_segment] at ht
    exact (sharp_interval u hu₀ hu₁).mp ht
  · intro h s hs
    rw [← ray_segment]
    exact ray_bound s u hs.1 hu₀.le h

/-- A single stochastic endpoint with a global chord bound but no convexity. -/
theorem gap_and_nonconvexity :
    (∀ u ∈ Set.Icc (0 : ℝ) 1,
      (ray (u*(-(1/3)))).permanent ≤
       (1-u) * (ray 0).permanent + u * (ray (-(1/3))).permanent) ∧
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1)
      (fun u => (ray (u*(-(1/3)))).permanent) := by
  exact ⟨(full_chord_iff _).mpr (by norm_num), chord_without_convexity⟩

#print axioms uniform_ray_iff
#print axioms full_chord_iff
#print axioms gap_and_nonconvexity
end MathResearch.PermanentBoundary
