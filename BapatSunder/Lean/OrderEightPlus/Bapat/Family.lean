import Bapat.Polygon
import Bapat.FamilyArithmetic
import Bapat.RayleighLower

/-! Two polygons give an exact Rayleigh violation in every order at least nine. -/

open Finset Matrix Polynomial
open scoped ComplexOrder Matrix

noncomputable section
namespace BapatUpper

def radius (k : ℕ) : ℂ :=
  (Real.sqrt (mag k / 2) : ℂ) * (1 + Complex.I)

def familySlopes (k : ℕ) (ζ : ℂ) : Fin (k+9) → ℂ :=
  Fin.addCases (m := k+5) (n := 4) (fun i => (1/2 : ℂ) * ζ ^ i.val)
    (fun j => radius k * Complex.I ^ j.val)

private theorem primitive_I : IsPrimitiveRoot Complex.I 4 := by
  have h := Complex.isPrimitiveRoot_exp 4 (by decide)
  push_cast at h
  rw [show (2 * (Real.pi : ℂ) * Complex.I / 4) = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I] at h
  exact h

private theorem mag_nonneg (k : ℕ) : 0 ≤ mag k := by unfold mag; positivity

private theorem radius_norm (k : ℕ) : Complex.normSq (radius k) = mag k := by
  have h := Real.sq_sqrt (show 0 ≤ mag k / 2 from div_nonneg (mag_nonneg k) (by norm_num))
  rw [radius, Complex.normSq_mul, Complex.normSq_ofReal]
  have e : Complex.normSq (1 + Complex.I) = 2 := by norm_num [Complex.normSq_apply]
  rw [e, ← pow_two, h]
  ring

private theorem radius_fourth (k : ℕ) : radius k ^ 4 = -((mag k : ℂ) ^ 2) := by
  have h := Real.sq_sqrt (show 0 ≤ mag k / 2 from div_nonneg (mag_nonneg k) (by norm_num))
  have e : ((1 : ℂ) + Complex.I) ^ 4 = -4 := by
    rw [show ((1 : ℂ) + Complex.I)^4 = (1+2*Complex.I+Complex.I^2)^2 by ring,
      Complex.I_sq]
    calc
      (1 + 2 * Complex.I + -1) ^ 2 = 4 * Complex.I^2 := by ring
      _ = (-4 : ℂ) := by rw [Complex.I_sq]; norm_num
  rw [radius, mul_pow, e, show 4 = 2*2 by decide, pow_mul]
  norm_cast
  rw [h]
  norm_num
  ring

theorem family_form (k : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k+5)) :
    Bapat.form (spinOf (familySlopes k ζ)) =
      (1 - C ((-(1/2 : ℂ))^(k+5)) * X^(k+5)) * (1 + C ((mag k : ℂ)^2)*X^4) := by
  simp only [Bapat.form, spinOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, map_one]
  change (∏ i : Fin ((k+5)+4), (1 + C (familySlopes k ζ i)*X : ℂ[X])) = _
  rw [Fin.prod_univ_add]
  simp only [familySlopes,Fin.addCases_left,Fin.addCases_right]
  rw [Fin.prod_univ_eq_prod_range (fun i => (1 + C ((1/2 : ℂ)*ζ^i)*X : ℂ[X])) (k+5),
    Fin.prod_univ_eq_prod_range (fun i => (1+C (radius k * Complex.I^i)*X : ℂ[X])) 4]
  rw [polynomial_polygon hζ (by omega), polynomial_polygon primitive_I (by decide)]
  rw [show (-radius k)^4 = radius k^4 by ring,radius_fourth,map_neg,neg_mul,sub_neg_eq_add]

private theorem family_form_expand (k : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k+5)) :
    Bapat.form (spinOf (familySlopes k ζ)) =
      1 + C ((mag k : ℂ)^2)*X^4 +
        C (-((-(1/2 : ℂ))^(k+5)))*X^(k+5) +
        C (-((-(1/2 : ℂ))^(k+5)) * (mag k : ℂ)^2)*X^(k+9) := by
  rw [family_form k ζ hζ,
    show (X : ℂ[X])^(k+9) = X^(k+5)*X^4 by rw [←pow_add]]
  simp only [map_mul,map_neg]
  ring

theorem family_centered (k : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k+5)) :
    ∑ i, familySlopes k ζ i = 0 := by
  rw [← coeff1_linear_prod]
  change (Bapat.form (spinOf (familySlopes k ζ))).coeff 1 = 0
  rw [family_form_expand k ζ hζ]
  simp only [coeff_add, coeff_one, coeff_C_mul_X_pow]
  have hm : (1 : ℕ) ≠ k+5 := by omega
  have hn : (1 : ℕ) ≠ k+9 := by omega
  simp [hm, hn]

theorem family_T (k : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k+5)) :
    T (familySlopes k ζ) = (k+5 : ℝ)/4 + 4*mag k := by
  have hUnit : Complex.normSq ζ = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one
      (by omega), one_pow]
  unfold T
  change (∑ i : Fin ((k+5)+4), Complex.normSq (familySlopes k ζ i)) = _
  rw [Fin.sum_univ_add]
  simp only [familySlopes,Fin.addCases_left,Fin.addCases_right,Complex.normSq_mul,
    map_pow,hUnit,Complex.normSq_I,one_pow,mul_one,radius_norm,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hs : Complex.normSq (1/2 : ℂ) = (1/4 : ℝ) := by norm_num [Complex.normSq_apply]
  rw [hs]
  push_cast
  ring


private theorem norm_coeff_pow (q : ℕ) :
    Complex.normSq (-((-(1/2 : ℂ))^q)) = 1/(4 : ℝ)^q := by
  rw [Complex.normSq_neg, map_pow, Complex.normSq_neg]
  have hk : Complex.normSq (1/2 : ℂ) = (1/4 : ℝ) := by norm_num [Complex.normSq_apply]
  rw [hk, div_pow, one_pow]

private theorem norm_coeff_mag (k : ℕ) :
    Complex.normSq ((mag k : ℂ)^2) = mag k^4 := by
  rw [map_pow, Complex.normSq_ofReal]
  ring

theorem family_permanent (k : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k+5)) :
    (Bapat.gram (spinOf (familySlopes k ζ))).permanent.re =
      ((k+9).factorial : ℝ) +
        (24 * ((k+5).factorial : ℝ)) * mag k^4 +
        (24 * ((k+5).factorial : ℝ)) * (1/(4 : ℝ)^(k+5)) +
        ((k+9).factorial : ℝ) * (1/(4 : ℝ)^(k+5)) * mag k^4 := by
  let n := k+9
  let m := k+5
  let u := spinOf (familySlopes k ζ)
  have hu : Fintype.card (Fin (k+9)) = n := Fintype.card_fin _
  have h₀ₘ : 0 ≠ m := by dsimp [m]; omega
  have h₀ₙ : 0 ≠ n := by dsimp [n]; omega
  have h₄ₘ : 4 ≠ m := by dsimp [m]; omega
  have h₄ₙ : 4 ≠ n := by dsimp [n]; omega
  have hₘₙ : m ≠ n := by dsimp [m,n]; omega
  have hc : ∀ j, Bapat.coeff u j =
      (if j = 0 then 1 else 0) +
      (if j = 4 then (mag k : ℂ)^2 else 0) +
      (if j = m then -((-(1/2 : ℂ))^m) else 0) +
      (if j = n then -((-(1/2 : ℂ))^m) * (mag k : ℂ)^2 else 0) := by
    intro j
    unfold Bapat.coeff u
    rw [family_form_expand k ζ hζ]
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_one, m,n]
  change (Bapat.gram u).permanent.re = _
  rw [Bapat.permanent_gram]
  simp only [hu,Complex.re_sum]
  have hr (j : ℕ) : (((j.factorial : ℂ) * ((n-j).factorial : ℂ) *
        star (Bapat.coeff u j) * Bapat.coeff u j)).re =
      ((j.factorial : ℝ) * ((n-j).factorial : ℝ)) * Complex.normSq (Bapat.coeff u j) := by
    have he (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    rw [mul_assoc _ (star _) _, he]
    simp [Complex.mul_re]
  simp_rw [hr]
  let I : Finset ℕ := {0,4,m,n}
  have hi : I ⊆ range (n+1) := by
    unfold I
    simp [Finset.insert_subset_iff,show 4 < n+1 by dsimp [n];omega,
      show m < n+1 by dsimp [m,n];omega]
  have hz (i : ℕ) (_hi : i ∈ range (n+1)) (hn : i ∉ I) :
      ((i.factorial : ℝ) * ((n-i).factorial : ℝ)) * Complex.normSq (Bapat.coeff u i) = 0 := by
    have hn' : i ≠ 0 ∧ i ≠ 4 ∧ i ≠ m ∧ i ≠ n := by
      simpa [I,not_or] using hn
    simp [hc,hn'.1,hn'.2.1,hn'.2.2.1,hn'.2.2.2]
  rw [←Finset.sum_subset hi hz]
  have h4 : n-4=m := by dsimp [m,n]; omega
  have hm : n-m=4 := by dsimp [m,n]; omega
  unfold I
  rw [Finset.sum_insert (by simp [h₀ₘ,h₀ₙ]), Finset.sum_insert (by simp [h₄ₘ,h₄ₙ]),
    Finset.sum_insert (by simp [hₘₙ]), Finset.sum_singleton]
  simp [hc,h₀ₘ,h₀ₙ,h₄ₘ,h₄ₙ,hₘₙ,h₀ₘ.symm,h₀ₙ.symm,h₄ₘ.symm,h₄ₙ.symm,
    hₘₙ.symm,h4,hm,norm_coeff_mag,norm_coeff_pow,Complex.normSq_mul,m,n]
  norm_num
  ring_nf
  rw [show (1/4 : ℝ) = 4⁻¹ by rw [one_div]]

private theorem factorial_ratio (k : ℕ) :
    ((k+9).factorial : ℝ) =
      ((k:ℝ)+9)*((k:ℝ)+8)*((k:ℝ)+7)*((k:ℝ)+6)*((k+5).factorial : ℝ) := by
  simp only [show k+9 = (k+8)+1 by rfl,show k+8=(k+7)+1 by rfl,
    show k+7=(k+6)+1 by rfl,show k+6=(k+5)+1 by rfl,Nat.factorial_succ]
  push_cast
  ring

theorem family_permanent_lt (k : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k+5)) :
    (Bapat.gram (spinOf (familySlopes k ζ))).permanent.re <
      ((k+9).factorial : ℝ) * (T (familySlopes k ζ) / (k+8 : ℝ)) := by
  have hp : (0 : ℝ) < ((k+9).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hv : (24 * ((k+5).factorial : ℝ)) =
      ((k+9).factorial : ℝ) /
        (((k:ℝ)+9)*((k:ℝ)+8)*((k:ℝ)+7)*((k:ℝ)+6)/24) := by
    rw [factorial_ratio]
    have h : (0 : ℝ) < ((k:ℝ)+9)*((k:ℝ)+8)*((k:ℝ)+7)*((k:ℝ)+6) := by positivity
    field_simp [ne_of_gt h]
    ring
  have h := family_arithmetic k
  dsimp at h
  have he1 : ((k:ℝ)+9)-4 = (k:ℝ)+5 := by ring
  have he2 : ((k:ℝ)+9)-1 = (k:ℝ)+8 := by ring
  have he3 : ((k:ℝ)+9)-2 = (k:ℝ)+7 := by ring
  have he4 : ((k:ℝ)+9)-3 = (k:ℝ)+6 := by ring
  rw [he1,he2,he3,he4] at h
  rw [mul_comm ((k+9).factorial : ℝ)]
  apply (div_lt_iff₀ hp).mp
  rw [family_permanent k ζ hζ, family_T k ζ hζ, hv]
  -- Divide the four exact terms by n! and collect the two terms of order 4^{-m}.
  have hsum : (((k+9).factorial : ℝ) +
        ((k+9).factorial : ℝ) /
          (((k:ℝ)+9)*((k:ℝ)+8)*((k:ℝ)+7)*((k:ℝ)+6)/24) * mag k^4 +
        ((k+9).factorial : ℝ) /
          (((k:ℝ)+9)*((k:ℝ)+8)*((k:ℝ)+7)*((k:ℝ)+6)/24) * (1/(4 : ℝ)^(k+5)) +
        ((k+9).factorial : ℝ) * (1/(4 : ℝ)^(k+5)) * mag k^4) /
      ((k+9).factorial : ℝ) =
      1 + mag k^4 / (((k:ℝ)+9)*((k:ℝ)+8)*((k:ℝ)+7)*((k:ℝ)+6)/24) +
        (mag k^4 + 1/(((k:ℝ)+9)*((k:ℝ)+8)*((k:ℝ)+7)*((k:ℝ)+6)/24)) /
          (4 : ℝ)^(k+5) := by
    have hd : (0 : ℝ) < ((k:ℝ)+9)*((k:ℝ)+8)*((k:ℝ)+7)*((k:ℝ)+6)/24 := by positivity
    have hb : (0 : ℝ) < (4:ℝ)^(k+5) := by positivity
    field_simp [ne_of_gt hp,ne_of_gt hd,ne_of_gt hb]; ring
  rw [hsum]
  exact h


private theorem dot_test_norm {n : ℕ} (z : Fin n → ℂ) :
    star (fun i => star (z i)) ⬝ᵥ (fun i => star (z i)) = (T z : ℂ) := by
  simp only [dotProduct,Pi.star_apply,star_star,T,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def,Complex.mul_conj]

private theorem rayleigh_weight (k : ℕ) :
    ((k+8).factorial : ℝ) + ((k+7).factorial : ℝ) =
      ((k+9).factorial : ℝ) / ((k:ℝ)+8) := by
  have h : (0 : ℝ) < (k:ℝ)+8 := by positivity
  apply (eq_div_iff (ne_of_gt h)).mpr
  simp only [show k+9=(k+8)+1 by rfl, show k+8=(k+7)+1 by rfl, Nat.factorial_succ]
  push_cast
  ring

theorem family_misses_bound (k : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (k+5)) :
    ¬ Bapat.Bound (Bapat.gram (spinOf (familySlopes k ζ))) := by
  let z := familySlopes k ζ
  let A := Bapat.gram (spinOf z)
  intro h
  let v : Fin (k+9) → ℂ := fun i => star (z i)
  change (A.permanent • (1 : Matrix (Fin (k+9)) (Fin (k+9)) ℂ) - Bapat.F A).PosSemidef at h
  have ht : 0 < T z := by
    change 0 < T (familySlopes k ζ)
    rw [family_T k ζ hζ]
    have hh := mag_nonneg k
    positivity
  have hn : star v ⬝ᵥ v = (T z : ℂ) := dot_test_norm z
  have hh := h.2 v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, hn] at hh
  have hre := hh.1
  simp only [Complex.zero_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hQ : (star v ⬝ᵥ Bapat.F A *ᵥ v).re =
      (∑ i, ∑ j, star (star (z i)) * Bapat.F A i j * star (z j)).re := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hQ] at hre
  have hLow := rayleigh_lower (n := k+7) z (family_centered k ζ hζ)
  have hUpper := mul_lt_mul_of_pos_right (family_permanent_lt k ζ hζ) ht
  change A.permanent.re * T z <
    ((k+9).factorial : ℝ) * (T z / (k+8 : ℝ)) * T z at hUpper
  have hw :
      ((k+9).factorial : ℝ) * (T z / (k+8 : ℝ)) * T z =
      (((k+8).factorial : ℝ) + ((k+7).factorial : ℝ)) * (T z)^2 := by
    rw [rayleigh_weight]
    ring
  rw [hw] at hUpper
  change (((k+8).factorial : ℝ) + ((k+7).factorial : ℝ)) * (T z)^2 ≤
    (∑ i, ∑ j, star (star (z i)) * Bapat.F A i j * star (z j)).re at hLow
  linarith

/-- Exact counterexamples in the orders strictly above eight. -/
theorem counterexample_add_nine (k : ℕ) :
    ∃ A : Matrix (Fin (k+9)) (Fin (k+9)) ℂ, A.PosSemidef ∧ A.rank ≤ 2 ∧ ¬ Bapat.Bound A := by
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k+5 : ℕ))
  have hζ : IsPrimitiveRoot ζ (k+5) := Complex.isPrimitiveRoot_exp _ (by omega)
  exact ⟨_,Bapat.gram_posSemidef _,Bapat.gram_rank_le _,family_misses_bound k ζ hζ⟩

#print axioms counterexample_add_nine

#print axioms family_permanent
#print axioms family_permanent_lt

#print axioms family_form
#print axioms family_centered
#print axioms family_T
end BapatUpper

