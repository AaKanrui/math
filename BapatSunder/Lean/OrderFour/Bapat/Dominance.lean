import Bapat.Packed

open Matrix Finset BigOperators

namespace Bapat.Packed

noncomputable section
variable {n : ℕ}

private theorem entry_bound (x y a : ℝ) : -|a| *(x^2+y^2) ≤ 2*(x*(a*y)) := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    nlinarith [mul_nonneg ha (sq_nonneg (x+y))]
  · rw [abs_of_nonpos ha]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (x-y))]

theorem pd_of_margin (M : Matrix (Fin n) (Fin n) ℝ) (hs : M.IsHermitian)
    (hm : ∀ i, ∑ j, |M i j| < 2 * M i i) : M.PosDef := by
  refine ⟨hs, ?_⟩
  intro x hx
  have hev (i j : Fin n) : M j i = M i j := by
    simpa using hs.apply i j
  have he (i j : Fin n) :
      (if j = i then 4 * M i i * x i ^2 else 0) -
        (|M i j| * x i ^2 + |M i j| * x j ^2) ≤ 2*(x i * (M i j * x j)) := by
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl]
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (M i i)) (sq_nonneg (x i))]
    · rw [if_neg hj]
      linarith [entry_bound (x i) (x j) (M i j)]
  have hsum := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun i _ => sum_le_sum (s := (univ : Finset (Fin n))) (fun j _ => he i j))
  have hswap : (∑ i, ∑ j, |M i j| * x j ^2) = ∑ i, ∑ j, |M i j| * x i ^2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hev j i]
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true] at hsum
  rw [hswap] at hsum
  simp only [← sum_mul, ← mul_sum] at hsum
  have hpos : 0 < ∑ i, (2 * M i i - ∑ j, |M i j|) * x i ^ 2 := by
    apply sum_pos'
    · exact fun i _ => mul_nonneg (sub_nonneg.mpr (hm i).le) (sq_nonneg _)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact ⟨i, mem_univ _, mul_pos (sub_pos.mpr (hm i)) (sq_pos_of_ne_zero hi)⟩
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at hpos
  simp only [star_trivial, Matrix.mulVec, dotProduct]
  simp only [mul_assoc, ← mul_sum] at hsum
  linarith


theorem pd_of_congruence (H W : Matrix (Fin n) (Fin n) ℝ) (hs : H.IsHermitian)
    (hm : ∀ i, ∑ j, |(W*H*Wᵀ) i j| < 2 * (W*H*Wᵀ) i i) : H.PosDef := by
  have hS : (W*H*Wᵀ).IsHermitian := by
    have hh : Hᵀ = H := by ext i j; simpa using hs.apply i j
    unfold Matrix.IsHermitian
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      hh, Matrix.mul_assoc]
  have hp := pd_of_margin _ hS hm
  have hw : Function.Surjective Wᵀ.mulVec := by
    rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    have hu := hp.isUnit
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hu
    exact (IsUnit.mul_iff.mp hu).2
  refine ⟨hs, ?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := hw x
  have hy : y ≠ 0 := by intro h; exact hx (by rw [h, Matrix.mulVec_zero])
  have hey := hp.2 y hy
  simp only [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y W,
    Matrix.mulVec_transpose] at hey ⊢
  exact hey

def realMat (F : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (F i j : ℝ)

private theorem real_congr_cast (F W : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    ((W*F*Wᵀ) i j : ℝ) = (realMat W * realMat F * (realMat W)ᵀ) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, realMat, Matrix.of_apply,
    Int.cast_sum, Int.cast_mul]

private theorem real_dot_bound (hn : n ≤ 200) (v w : Fin n → ℝ) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : ∀ i, |v i| ≤ b) (hw : ∀ i, |w i| ≤ c) :
    |∑ i, v i * w i| ≤ 200*b*c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, b*c := sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hv i) (hw i) (abs_nonneg _) hb
    _ = (n:ℝ) * (b*c) := by simp [nsmul_eq_mul]
    _ ≤ 200 * (b*c) := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (mul_nonneg hb hc)
    _ = _ := by ring


/-- Every symmetric perturbation of the integer base, within the indicated
entrywise box, is strictly positive definite. -/
theorem Dominates.posDef {F W : Matrix (Fin n) (Fin n) ℤ} (hd : Dominates F W)
    (H : Matrix (Fin n) (Fin n) ℝ) (hs : H.IsHermitian)
    (hH : ∀ i j, |H i j - (F i j : ℝ)| ≤ 2^45) : H.PosDef := by
  let V := realMat W
  let Z := realMat F
  let S := V*Z*Vᵀ
  let A := V*H*Vᵀ
  have hv (i j : Fin n) : |V i j| ≤ 2^44 := by
    change |(W i j : ℝ)| ≤ 2^44
    exact_mod_cast hd.small i j
  have h1 (i j : Fin n) : |(V*(H-Z)) i j| ≤ 200*2^44*2^45 := by
    rw [Matrix.mul_apply]
    exact real_dot_bound hd.size _ _ (by norm_num) (by norm_num)
      (hv i) (fun a => hH a j)
  let K : ℝ := 200 * (200*2^44*2^45) * 2^44
  have h2 (i j : Fin n) : |A i j - S i j| ≤ K := by
    change |(V*H*Vᵀ - V*Z*Vᵀ) i j| ≤ K
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.mul_apply]
    exact real_dot_bound hd.size _ _ (by norm_num) (by norm_num)
      (h1 i) (fun a => hv j a)
  apply pd_of_congruence H V hs
  intro i
  have hm : (2:ℝ)^158 + ∑ j, |S i j| < 2*S i i := by
    have hh : (2:ℝ)^158 + ∑ j, |((W*F*Wᵀ) i j : ℝ)| <
        2 * ((W*F*Wᵀ) i i : ℝ) := by exact_mod_cast hd.margin i
    simp_rw [real_congr_cast] at hh
    exact hh
  have hu : ∑ j, |A i j| ≤ ∑ j, |S i j| + 200*K := by
    calc
      _ ≤ ∑ j, (|S i j| + K) := by
        apply sum_le_sum
        intro j _
        have hh := abs_add_le (S i j) (A i j - S i j)
        rw [add_sub_cancel] at hh
        exact hh.trans (add_le_add_left (h2 i j) _)
      _ = ∑ j, |S i j| + (n:ℝ)*K := by simp [sum_add_distrib, nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hd.size
  have hl : S i i - A i i ≤ K := by linarith [(abs_le.mp (h2 i i)).1]
  have he : 202*K ≤ (2:ℝ)^158 := by norm_num [K]
  change ∑ j, |A i j| < 2*A i i
  linarith

theorem Dominates.base_posDef {F W : Matrix (Fin n) (Fin n) ℤ} (hd : Dominates F W) :
    (realMat F).PosDef := by
  apply hd.posDef
  · unfold Matrix.IsHermitian
    ext i j
    have h := congrArg (fun M => M i j) hd.symm
    simp only [Matrix.transpose_apply] at h
    simp [Matrix.conjTranspose_apply, realMat, h]
  · intros; norm_num [realMat]


abbrev Corrections := List (ℕ × ℤ)

def findCorr : Corrections → ℕ → ℤ
  | [], _ => 0
  | (i,v) :: xs, j => if i = j then v else findCorr xs j

def smallCorr (d : ℕ) : Corrections → Bool
  | [] => true
  | (_,v) :: xs => Nat.ble v.natAbs (d*2^45) && smallCorr d xs

def triIndex (i j : ℕ) : ℕ :=
  max i j * (max i j + 1) / 2 + min i j

theorem findCorr_bound {d : ℕ} {xs : Corrections} (hc : smallCorr d xs = true) (t : ℕ) :
    |(findCorr xs t : ℝ)| ≤ (d:ℝ)*2^45 := by
  induction xs with
  | nil => simp [findCorr]
  | cons p xs ih =>
    rcases p with ⟨i,v⟩
    rw [smallCorr, Bool.and_eq_true, Nat.ble_eq] at hc
    rw [findCorr]
    split
    · have hv : |v| ≤ (d:ℤ)*2^45 := by
        simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
          (Int.ofNat_le.mpr hc.1)
      exact_mod_cast hv
    · exact ih hc.2

def adjusted (F : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) (xs : Corrections) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (F i j : ℝ) + (findCorr xs (triIndex i j) : ℝ) / (d:ℝ)

theorem Dominates.adjusted_posDef {F W : Matrix (Fin n) (Fin n) ℤ} (hd : Dominates F W)
    {d : ℕ} (hp : 0 < d) {xs : Corrections} (hc : smallCorr d xs = true) :
    (adjusted F d xs).PosDef := by
  apply hd.posDef
  · unfold Matrix.IsHermitian
    ext i j
    have h := congrArg (fun M => M j i) hd.symm
    simp only [Matrix.transpose_apply] at h
    have hj : triIndex j i = triIndex i j := by simp only [triIndex, max_comm j.val i.val, min_comm j.val i.val]
    simp [Matrix.conjTranspose_apply, adjusted, h, hj]
  · intro i j
    simp only [adjusted, Matrix.of_apply, add_sub_cancel_left, abs_div,
      abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    rw [div_le_iff₀ (by exact_mod_cast hp : (0:ℝ) < d), mul_comm]
    exact findCorr_bound hc _

def integerGram (F : Matrix (Fin n) (Fin n) ℤ) (d : ℕ) (xs : Corrections) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (d:ℤ) * F i j + findCorr xs (triIndex i j)

theorem Dominates.integerGram_posDef {F W : Matrix (Fin n) (Fin n) ℤ} (hd : Dominates F W)
    {d : ℕ} (hp : 0 < d) {xs : Corrections} (hc : smallCorr d xs = true) :
    (realMat (integerGram F d xs)).PosDef := by
  have ha := hd.adjusted_posDef hp hc
  have hpos : (0:ℝ) < d := by exact_mod_cast hp
  have he : realMat (integerGram F d xs) = (d:ℝ) • (adjusted F d xs) := by
    ext i j
    simp only [realMat, integerGram, Matrix.of_apply, Matrix.smul_apply, adjusted,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, mul_add,
      mul_div_cancel₀ _ (ne_of_gt hpos)]
  rw [he]
  refine ⟨?_,?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, ha.1.eq, star_trivial]
  · intro x hx
    rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_pos hpos (ha.2 x hx)

end
end Bapat.Packed
