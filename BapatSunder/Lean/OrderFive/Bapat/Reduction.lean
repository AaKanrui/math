import Bapat.Coefficients

open Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder

noncomputable section
namespace Bapat

variable {ι : Type} [Fintype ι] [DecidableEq ι]


/-- Every complex PSD matrix of rank ≤ 2 has a two-coordinate Gram model.
    Zero eigenvalues can all be suppressed; pad the remaining list with zeros. -/
theorem exists_gram {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (hr : A.rank ≤ 2) :
    ∃ u : ι → Fin 2 → ℂ, A = gram u := by
  classical
  let ev := ha.1.eigenvalues
  let U : Matrix ι ι ℂ := ha.1.eigenvectorUnitary
  let J := {k : ι // ev k ≠ 0}
  have hcard : Fintype.card J ≤ Fintype.card (Fin 2) := by
    rw [ha.1.rank_eq_card_non_zero_eigs] at hr
    rw [Fintype.card_fin]
    exact hr
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let v (i : ι) (k : J) : ℂ := star (U i k.1) * (Real.sqrt (ev k.1) : ℂ)
  let u (i : ι) := Function.extend e (v i) (fun _ => (0 : ℂ))
  refine ⟨u, ?_⟩
  ext i j
  have hu : gram u i j = ∑ k : J, star (v i k) * v j k := by
    symm
    unfold gram
    rw [Matrix.of_apply]
    apply Fintype.sum_of_injective e e.injective
    · intro k hk
      simp [u, Function.extend_apply' _ _ k hk]
    · intro k
      simp [u, e.injective.extend_apply]
  rw [hu]
  let f (k : ι) : ℂ := U i k * (ev k : ℂ) * star (U j k)
  have hsum : A i j = ∑ k, f k := by
    have h := congrArg (fun M : Matrix ι ι ℂ => M i j) ha.1.spectral_theorem
    dsimp only at h
    rw [Matrix.mul_apply] at h
    simp only [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply] at h
    exact h
  rw [hsum]
  symm
  apply Fintype.sum_of_injective (fun k : J => k.val) Subtype.val_injective
  · intro k hk
    have hz : ev k = 0 := by
      exact Classical.byContradiction fun hne => hk ⟨⟨k,hne⟩,rfl⟩
    simp [f,hz]
  · intro k
    have hs : (Real.sqrt (ev k.val) : ℂ)^2 = (ev k.val : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (ha.eigenvalues_nonneg k.val)
    simp only [v, map_mul, star_star, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply, f]
    rw [← hs]
    ring


theorem F_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (F A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [F_apply, star_sum, apply_ite star, star_zero, star_prod]
  apply Fintype.sum_equiv (Equiv.inv (Perm ι))
  intro σ
  change (if σ i = j then _ else _) = (if σ⁻¹ j = i then _ else _)
  have he : (σ⁻¹ j = i) ↔ σ i = j := by
    rw [← σ.apply_eq_iff_eq]
    simp
    tauto
  simp only [he]
  split_ifs
  · apply Fintype.prod_equiv σ
    intro k
    change star (A (σ k) k) = A (σ⁻¹ (σ k)) (σ k)
    rw [Perm.inv_apply_self, hA.apply]
  · rfl


theorem F_quadratic (A : Matrix ι ι ℂ) (z : ι → ℂ) :
    star z ⬝ᵥ F A *ᵥ z =
      ∑ σ : Perm ι, ∑ j, star (z (σ j)) * (∏ k, A (σ k) k) * z j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, F_apply, Finset.mul_sum,
    Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Finset.sum_comm]
  -- outer j, middle i, inner σ
  conv_lhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp [mul_assoc]

theorem F_quadratic_relabel (A : Matrix ι ι ℂ) (z : ι → ℂ) (τ : Perm ι) :
    star z ⬝ᵥ F A *ᵥ z =
      ∑ σ : Perm ι, ∑ j, star (z (σ j)) * (∏ k, A (σ k) (τ k)) * z (τ j) := by
  rw [F_quadratic]
  apply Fintype.sum_equiv (Equiv.mulRight τ)
  intro σ
  symm
  apply Fintype.sum_equiv τ
  intro j
  have h : (∏ k, A (σ (τ k)) (τ k)) = ∏ k, A (σ k) k :=
    Equiv.prod_comp τ (fun k => A (σ k) k)
  simp [h]

def wave (u : ι → Fin 2 → ℂ) (z : ι → ℂ) (j : ι) (c : ι → Fin 2) :=
    ∑ σ : Perm ι, z (σ j) * ∏ k, u (σ k) (c k)

private theorem F_expand (u : ι → Fin 2 → ℂ) (z : ι → ℂ)
    (σ τ : Perm ι) (j : ι) :
    star (z (σ j)) * (∏ k, gram u (σ k) (τ k)) * z (τ j) =
    ∑ c : ι → Fin 2,
      star (z (σ j) * ∏ k, u (σ k) (c k)) * (z (τ j) * ∏ k, u (τ k) (c k)) := by
  simp only [gram, Matrix.of_apply, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  simp only [StarMul.star_mul, star_prod, Finset.prod_mul_distrib]
  ring


theorem F_quadratic_wave (u : ι → Fin 2 → ℂ) (z : ι → ℂ) :
    (Fintype.card (Perm ι) : ℂ) * (star z ⬝ᵥ F (gram u) *ᵥ z) =
       ∑ j, ∑ c : ι → Fin 2, star (wave u z j c) * wave u z j c := by
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  have e : ∀ τ : Perm ι, star z ⬝ᵥ F (gram u) *ᵥ z =
      ∑ σ : Perm ι, ∑ j, ∑ c : ι → Fin 2,
       star (z (σ j) * ∏ k, u (σ k) (c k)) * (z (τ j) * ∏ k, u (τ k) (c k)) := by
    intro τ
    rw [F_quadratic_relabel _ _ τ]
    simp_rw [F_expand]
  refine Eq.trans (Finset.sum_congr rfl (fun τ _ => e τ)) ?_
  simp only [wave, star_sum, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext τ
    rw [Finset.sum_comm]
    arg 2
    ext j
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_comm)

theorem F_posSemidef (u : ι → Fin 2 → ℂ) : (F (gram u)).PosSemidef := by
  refine ⟨F_isHermitian (gram_posSemidef u).1, ?_⟩
  intro z
  have h : (0 : ℂ) ≤ (Fintype.card (Perm ι) : ℂ) * (star z ⬝ᵥ F (gram u) *ᵥ z) := by
    rw [F_quadratic_wave]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
  rw [Complex.nonneg_iff] at h ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, add_zero] at h
  have hr : (0 : ℝ) < (Fintype.card (Perm ι) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨nonneg_of_mul_nonneg_right h.1 hr, ((mul_eq_zero.mp h.2.symm).resolve_left hr.ne').symm⟩


omit [DecidableEq ι] in
theorem form_ne_zero {u : ι → Fin 2 → ℂ} (hu : ∀ i, u i ≠ 0) :
    form u ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ h
  apply hu i
  funext k
  fin_cases k
  · have he := congrArg (fun g : Polynomial ℂ => g.coeff 0) h
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] using he
  · have he := congrArg (fun g : Polynomial ℂ => g.coeff 1) h
    simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] using he

theorem coeff_ne_zero {u : ι → Fin 2 → ℂ} (hu : ∀ i, u i ≠ 0) :
    ∃ k ∈ Finset.range (Fintype.card ι + 1), coeff u k ≠ 0 := by
  by_contra! h
  apply form_ne_zero hu
  ext k
  rw [Polynomial.coeff_zero]
  by_cases hk : k ∈ Finset.range (Fintype.card ι + 1)
  · exact h k hk
  · change coeff u k = 0
    rw [coeff_expand]
    refine Finset.sum_eq_zero fun S _ => if_neg ?_
    intro he
    exact hk (Finset.mem_range.mpr (Nat.lt_succ_of_le (he ▸ Finset.card_le_univ S)))

theorem permanent_gram_pos {u : ι → Fin 2 → ℂ} (hu : ∀ i, u i ≠ 0) :
    0 < (gram u).permanent := by
  rw [permanent_gram]
  simp_rw [mul_assoc]
  refine Finset.sum_pos' ?_ ?_
  · intro k _
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (star_mul_self_nonneg _))
  · obtain ⟨k,hk,hc⟩ := coeff_ne_zero hu
    refine ⟨k, hk, ?_⟩
    exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (star_mul_self_pos (IsUnit.isRegular (isUnit_iff_ne_zero.mpr hc))))


theorem gram_zero_col {u : ι → Fin 2 → ℂ} {i : ι} (hi : u i = 0) :
    (gram u).permanent = 0 ∧ F (gram u) = 0 := by
  have hz (σ : Perm ι) : (∏ j, gram u (σ j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gram,hi])
  constructor
  · simp [Matrix.permanent, hz]
  · ext j k
    simp [F_apply, hz]

theorem Bound_of_zero_col {u : ι → Fin 2 → ℂ} {i : ι} (hi : u i = 0) :
    Bound (gram u) := by
  obtain ⟨hp,hf⟩ := gram_zero_col hi
  simpa [Bound,hp,hf] using
    (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)

theorem gram_reduction
    (h : ∀ u : ι → Fin 2 → ℂ, (∀ i, u i ≠ 0) → Bound (gram u))
    {A : Matrix ι ι ℂ} (ha : A.PosSemidef) (hr : A.rank ≤ 2) : Bound A := by
  obtain ⟨u, rfl⟩ := exists_gram ha hr
  by_cases hu : ∀ i, u i ≠ 0
  · exact h u hu
  push_neg at hu
  obtain ⟨i, hi⟩ := hu
  exact Bound_of_zero_col hi


end Bapat
end

