import Bapat.Coefficients

/-!
Polarization of the mixed two-coordinate permanent.
Each matrix contributes one entry to an evaluation. The diagonal identity
comes from grouping the two sets of chosen coordinates by their common size.
-/
open Matrix Equiv BigOperators ComplexConjugate Polynomial Finset
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Two := Fin 2 → Fin 2 → ℂ
abbrev AForm (ι : Type) := ContinuousMultilinearMap ℂ (fun _ : ι => Two) ℂ

def lin (x : Two) (b : Fin 2) : ℂ[X] := C (x 0 b) + C (x 1 b) * X

def outer2 (v u : Fin 2 → ℂ) : Two := fun a b => v a * star (u b)

def pick (S : Finset ι) (i : ι) : Fin 2 := if i ∈ S then 1 else 0

def cell (M : ι → Two) (S T : Finset ι) := ∏ i, M i (pick S i) (pick T i)

def expand2 (M : ι → Two) : ℂ :=
  ∑ k ∈ range (Fintype.card ι + 1), (k.factorial : ℂ) * ((Fintype.card ι - k).factorial : ℂ) *
    ∑ T ∈ univ.powersetCard k, ∑ S ∈ univ.powersetCard k, cell M S T

theorem cell_update (M : ι → Two) (i : ι) (S T : Finset ι) (x : Two) :
    cell (Function.update M i x) S T =
      x (pick S i) (pick T i) * ∏ j ∈ univ.erase i, M j (pick S j) (pick T j) := by
  rw [cell,← Finset.mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

def expandForm (ι : Type) [Fintype ι] [DecidableEq ι] : AForm ι where
  toMultilinearMap := MultilinearMap.mk' expand2 (by
    intro M i x y
    simp only [expand2,cell_update,Pi.add_apply,add_mul,sum_add_distrib,mul_add]) (by
    intro M i c x
    simp only [expand2,cell_update,Pi.smul_apply,smul_eq_mul,mul_assoc]
    simp_rw [← Finset.mul_sum]
    simp_rw [mul_left_comm _ c, Finset.mul_sum])
  cont := by
    change Continuous expand2
    unfold expand2 cell
    fun_prop

theorem coeff_card (u : ι → Fin 2 → ℂ) (k : ℕ) :
    coeff u k = ∑ S ∈ univ.powersetCard k, ∏ i, u i (pick S i) := by
  rw [coeff_expand, ← sum_filter]
  have hset : (univ.filter fun S : Finset ι => S.card = k) = univ.powersetCard k := by
    ext S
    simp
  rw [hset]
  apply sum_congr rfl
  intro S _
  rw [term, ← Finset.prod_mul_prod_compl S (fun i => u i (pick S i))]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [pick,hi]
  · exact prod_congr rfl fun i hi => by simp [pick,mem_compl.mp hi]

theorem expand_outer (u v : ι → Fin 2 → ℂ) :
    expand2 (fun i => outer2 (v i) (u i)) = (cross u v).permanent := by
  rw [permanent_cross,expand2]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc (_ * _),coeff_card,coeff_card,star_sum,sum_mul]
  congr 1
  apply sum_congr rfl
  intro T _
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  simp only [cell,outer2,prod_mul_distrib,star_prod,mul_comm]

def diagonalSum (n : ℕ) (x : Two) :=
  ∑ k ∈ range (n + 1), ((lin x 0)^(n-k) * (lin x 1)^k).coeff k

theorem expand_diag (x : Two) :
    expand2 (fun _ : ι => x) = ((Fintype.card ι).factorial : ℂ) * diagonalSum (Fintype.card ι) x := by
  rw [expand2,diagonalSum,mul_sum]
  apply sum_congr rfl
  intro k hk
  have ht : ∀ T ∈ (univ : Finset ι).powersetCard k,
      (∑ S ∈ univ.powersetCard k, cell (fun _ : ι => x) S T) =
        ((lin x 0)^(Fintype.card ι-k) * (lin x 1)^k).coeff k := by
    intro T hT
    change (∑ S ∈ univ.powersetCard k, ∏ i, (fun l => x l (pick T i)) (pick S i)) = _
    rw [← coeff_card (fun i l => x l (pick T i)) k, coeff, form]
    have hprod : (∏ i, lin x (pick T i)) =
        lin x 0 ^ (Fintype.card ι - k) * lin x 1 ^ k := by
      rw [← Finset.prod_mul_prod_compl T (fun i => lin x (pick T i)),mul_comm]
      have hc := (mem_powersetCard.mp hT).2
      have hc' : (Tᶜ).card = Fintype.card ι - k := by rw [card_compl,hc]
      rw [← hc',← hc,← prod_const,← prod_const]
      congr 1
      · exact prod_congr rfl fun i hi => by simp [pick,mem_compl.mp hi]
      · exact prod_congr rfl fun i hi => by simp [pick,hi]
    exact congrArg (fun p : ℂ[X] => p.coeff k) hprod
  rw [sum_congr rfl ht, sum_const, nsmul_eq_mul, card_powersetCard, card_univ]
  have hfac : ((Fintype.card ι).choose k : ℂ) * k.factorial *
      (Fintype.card ι - k).factorial = (Fintype.card ι).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [← hfac]
  ring

theorem expand_perm (M : ι → Two) (σ : Perm ι) : expand2 (fun i => M (σ i)) = expand2 M := by
  unfold expand2
  apply sum_congr rfl
  intro k _
  congr 1
  let f := σ.toEmbedding
  have h : ((univ : Finset ι).powersetCard k).map (mapEmbedding f).toEmbedding =
      univ.powersetCard k := by
    rw [← powersetCard_map]
    simp [f]
  have he : ∀ (S : Finset ι) i, pick (S.map f) (σ i) = pick S i := by
    intro S i
    simp [pick,f]
  conv_rhs => rw [← h, Finset.sum_map]
  apply sum_congr rfl
  intro T _
  conv_rhs => rw [Finset.sum_map]
  apply sum_congr rfl
  intro S _
  change cell (fun i => M (σ i)) S T = cell M (S.map f) (T.map f)
  unfold cell
  conv_rhs => rw [← Equiv.prod_comp σ] 
  simp only [he]

theorem polarize {n : ℕ} (A : AForm (Fin n)) (M : Fin n → Two)
    (h : ∀ x : Two, expand2 (fun _ : Fin n => x) = A (fun _ => x)) :
    (n.factorial : ℂ) * expand2 M = ∑ σ : Perm (Fin n), A (fun i => M (σ i)) := by
  have e : (fun x => expandForm (Fin n) (fun _ => x)) =
      (fun x => A (fun _ => x)) := funext h
  rw [← A.iteratedFDeriv_comp_diagonal 0, ← e, ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  change _ = ∑ σ : Perm (Fin n), expand2 (fun i => M (σ i))
  simp_rw [expand_perm]
  simp [Fintype.card_perm]
end Bapat
