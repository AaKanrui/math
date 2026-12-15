import Bapat.Basic

open Matrix Equiv BigOperators ComplexConjugate Polynomial
open scoped Matrix ComplexOrder

noncomputable section
namespace Bapat

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R : Type} [CommSemiring R]

def cross [Star R] (u v : ι → Fin 2 → R) : Matrix ι ι R :=
  Matrix.of fun i j => ∑ k, star (u i k) * v j k

def form (u : ι → Fin 2 → R) : R[X] :=
  ∏ i, (C (u i 0) + C (u i 1) * X)

def coeff (u : ι → Fin 2 → R) (k : ℕ) : R := (form u).coeff k


/-- Pick the second coordinate on S and the first outside S. -/
def term (u : ι → Fin 2 → R) (S : Finset ι) : R :=
  (∏ i ∈ S, u i 1) * ∏ i ∈ Sᶜ, u i 0

private theorem form_expand (u : ι → Fin 2 → R) :
    form u = ∑ S : Finset ι, C (term u S) * X ^ S.card := by
  unfold form
  simp_rw [add_comm (C _) (_ * X)]
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  unfold term
  rw [Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_prod, map_prod]
  ring

theorem coeff_expand (u : ι → Fin 2 → R) (k : ℕ) :
    coeff u k = ∑ S : Finset ι, if S.card = k then term u S else 0 := by
  rw [coeff, form_expand, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, eq_comm]

private def splitEquiv (S T : Finset ι) :
    {σ : Perm ι // ∀ i, i ∈ S ↔ σ i ∈ T} ≃
      (({i // i ∈ S} ≃ {i // i ∈ T}) × ({i // i ∉ S} ≃ {i // i ∉ T})) where
  toFun σ := (σ.val.subtypeEquiv σ.property,
    σ.val.subtypeEquiv fun i => not_congr (σ.property i))
  invFun q := ⟨Equiv.subtypeCongr q.1 q.2, by
    intro i
    by_cases h : i ∈ S
    · simp only [Equiv.subtypeCongr, Equiv.trans_apply,
        Equiv.sumCompl_apply_symm_of_pos _ _ h, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.sumCompl_apply_inl]
      exact iff_of_true h (q.1 ⟨i,h⟩).property
    · simp only [Equiv.subtypeCongr, Equiv.trans_apply,
        Equiv.sumCompl_apply_symm_of_neg _ _ h, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.sumCompl_apply_inr]
      exact iff_of_false h (q.2 ⟨i,h⟩).property⟩
  left_inv σ := by
    apply Subtype.ext
    ext i
    by_cases h : i ∈ S <;> simp [Equiv.subtypeCongr,h]
  right_inv q := by
    apply Prod.ext
    · ext i
      simp [Equiv.subtypeCongr, i.property]
    · ext i
      simp [Equiv.subtypeCongr, i.property]


omit [Fintype ι] [DecidableEq ι] in
private theorem image_iff (S T : Finset ι) (σ : Perm ι) :
    S.map σ.toEmbedding = T ↔ ∀ i, i ∈ S ↔ σ i ∈ T := by
  constructor
  · rintro rfl i
    simp
  · intro h
    ext x
    rw [← σ.apply_symm_apply x]
    simpa using h (σ.symm x)

private theorem fiber_card (S T : Finset ι) (h : S.card = T.card) :
    Fintype.card {σ : Perm ι // S.map σ.toEmbedding = T} =
      S.card.factorial * (Fintype.card ι - S.card).factorial := by
  classical
  have eh := Equiv.subtypeEquivRight (image_iff S T)
  rw [Fintype.card_congr eh, Fintype.card_congr (splitEquiv S T), Fintype.card_prod]
  have him : Fintype.card {i // i ∈ S} = Fintype.card {i // i ∈ T} := by
    simpa using h
  have hh : Fintype.card {i // i ∉ S} = Fintype.card {i // i ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, him]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq him),
      Fintype.card_equiv (Fintype.equivOfCardEq hh), Fintype.card_subtype_compl]
  simp

private theorem sum_perms (S : Finset ι) (f : Finset ι → R) :
    ∑ σ : Perm ι, f (S.map σ.toEmbedding) =
      (S.card.factorial : R) * ((Fintype.card ι - S.card).factorial : R) *
        ∑ T : Finset ι, if T.card = S.card then f T else 0 := by
  classical
  rw [← Fintype.sum_fiberwise (fun σ : Perm ι => S.map σ.toEmbedding), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : S.card = T.card
  · simp only [if_pos h.symm]
    have he : ∀ a : {σ : Perm ι // S.map σ.toEmbedding = T},
        f (S.map a.val.toEmbedding) = f T := fun a => congrArg f a.property
    simp only [he, Finset.sum_const, Finset.card_univ, fiber_card S T h, nsmul_eq_mul,
      Nat.cast_mul]
  · haveI : IsEmpty {σ : Perm ι // S.map σ.toEmbedding = T} :=
      ⟨fun x => h (by rw [← x.property, Finset.card_map])⟩
    simp [Ne.symm h]


private theorem mapped_compl (S : Finset ι) (σ : Perm ι) :
    (S.map σ.toEmbedding)ᶜ = (Sᶜ).map σ.toEmbedding := by
  ext x
  rw [← σ.apply_symm_apply x]
  simp

private theorem perm_term [StarRing R] (u v : ι → Fin 2 → R) (σ : Perm ι) :
    (∏ k, cross u v (σ k) k) =
       ∑ S : Finset ι, star (term u (S.map σ.toEmbedding)) * term v S := by
  simp only [cross, Matrix.of_apply, Fin.sum_univ_two]
  simp_rw [add_comm (star (u _ 0) * _) (_ * _)]
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  simp only [term, mapped_compl, Finset.prod_map, Equiv.coe_toEmbedding,
    Finset.prod_mul_distrib, StarMul.star_mul, star_prod]
  ring

/-- Permanent of a mixed, two-coordinate Gram matrix in the binary form basis.
    The weight k!(n-k)! counts permutations preserving the two color classes. -/
theorem permanent_cross [StarRing R] (u v : ι → Fin 2 → R) :
    (cross u v).permanent =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        (k.factorial : R) * ((Fintype.card ι - k).factorial : R) *
        star (coeff u k) * coeff v k := by
  unfold Matrix.permanent
  simp_rw [perm_term]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  conv_rhs =>
    simp only [coeff_expand v, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hmem : S.card ∈ Finset.range (Fintype.card ι + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S))
  simp only [Finset.sum_ite_eq, if_pos hmem]
  have h := sum_perms S (fun T => star (term u T))
  rw [h, coeff_expand, star_sum]
  simp only [apply_ite star, star_zero]

theorem permanent_gram [StarRing R] (u : ι → Fin 2 → R) :
    (gram u).permanent =
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        (k.factorial : R) * ((Fintype.card ι - k).factorial : R) *
        star (coeff u k) * coeff u k :=
  permanent_cross u u


end Bapat
end

