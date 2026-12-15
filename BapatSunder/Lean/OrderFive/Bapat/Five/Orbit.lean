import Bapat.Five.Core

/-! Orbit reductions for the observable on the left. The sums here are
unnormalized: each orbit counts all 120 label permutations. -/
open Finset Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder
noncomputable section
namespace Bapat.Five
set_option maxHeartbeats 1200000


def sum5 (p : Field → ℝ) (r : Field) : ℝ := ∑ σ : Perm Label, p (r ∘ σ)

theorem sum5_right (p : Field → ℝ) (r : Field) (τ : Perm Label) :
    sum5 (fun x => p (x ∘ τ)) r = sum5 p r :=
  Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun _=>rfl

def permute (i j : Label) : Perm Label := (swap 0 i) * (swap 1 ((swap 0 i) j))

theorem permute_hits {i j : Label} (h : i ≠ j) :
    permute i j 0 = i ∧ permute i j 1 = j := by
  have hk : 0 ≠ swap (0:Label) i j := by
    intro eq
    have hh := congrArg (swap (0:Label) i) eq
    apply h
    simpa using hh
  simp [permute, Perm.mul_apply, swap_apply_of_ne_of_ne (by decide : (0:Label) ≠ 1) hk]

theorem pairs (g : Label → Label → ℝ) :
    (∑ σ : Perm Label, (5 * g (σ 0) (σ 0) + 20 * g (σ 0) (σ 1))) =
     120 * (∑ i, ∑ j, g i j) := by
  let S (i j : Label) := ∑ σ : Perm Label, g (σ i) (σ j)
  have h (i j : Label) : S i j = if i = j then S 0 0 else S 0 1 := by
    split_ifs with he
    · subst j
      exact Fintype.sum_equiv (Equiv.mulRight (swap (0:Label) i)) _ _
        fun σ => by simp
    · have he' := permute_hits he
      exact Fintype.sum_equiv (Equiv.mulRight (permute i j)) _ _
        fun σ => by simp [he'.1, he'.2]
  have hR (σ : Perm Label) : (∑ i, ∑ j, g (σ i) (σ j)) = ∑ i, ∑ j, g i j := by
    exact Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => rfl
  have hS (i : Label) : ∑ j, S i j = S 0 0 + 4 * S 0 1 := by
    simp_rw [h i]
    have ha (j : Label) :
        (if i=j then S 0 0 else S 0 1) =
        (if i=j then S 0 0 - S 0 1 else 0) + S 0 1 := by split <;>ring
    simp_rw [ha]
    simp [sum_add_distrib,Label];ring
  calc
    _ = ∑ i, ∑ j, S i j := by
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      change 5 * S 0 0 + 20 * S 0 1 = _
      simp_rw [hS]
      simp [Label];ring
    _ = ∑ σ : Perm Label, ∑ i, ∑ j, g (σ i) (σ j) := by
      unfold S
      simp_rw [show ∀ i, (∑ j, ∑ σ : Perm Label, g (σ i) (σ j)) =
        ∑ σ : Perm Label, ∑ j, g (σ i) (σ j) from fun _ => sum_comm]
      rw [sum_comm]
    _ = _ := by simp [hR, Fintype.card_perm, Label, Nat.factorial]

theorem D_perm {u : Label → Fin 2 → ℂ} (hu : Units u)
    (σ : Perm Label) (i j : Label) :
    D (fromSpin u ∘ σ) i j = D (fromSpin u) (σ i) (σ j) := by
  have hv : Units (u ∘ σ) := fun i => hu (σ i)
  change D (fromSpin (u ∘ σ)) i j = _
  rw [D_eq hv,D_eq hu]
  simp only [Matrix.smul_apply,show gram (u ∘ σ)=(gram u).submatrix σ σ by rfl,F_relabel]

theorem P_perm {u : Label → Fin 2 → ℂ} (hu : Units u)
    (σ : Perm Label) : P (fromSpin u ∘ σ) = P (fromSpin u) := by
  simp only [P,D_perm hu]
  rw [Equiv.sum_comp σ (D (fromSpin u) (σ 0))]
  simp [D_eq hu,←mul_sum,F_sum_row]

theorem square_perm {u : Label → Fin 2 → ℂ} (hu : Units u) (σ : Perm Label)
    (i j : Label) :
    (D (fromSpin u ∘ σ) ^ 2) i j = (D (fromSpin u) ^ 2) (σ i) (σ j) := by
  simp only [sq, Matrix.mul_apply, D_perm hu]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

theorem D_herm {u : Label → Fin 2 → ℂ} (hu : Units u) :
    (D (fromSpin u)).IsHermitian := by
  rw [D_eq hu]
  have h := (F_posSemidef u).1
  unfold IsHermitian at h ⊢
  rw [Matrix.conjTranspose_smul,h]
  simp

theorem trace_four (M : Matrix Label Label ℂ) (hh : M.IsHermitian) :
    (M^4).trace.re = ∑ i, ∑ j, Complex.normSq ((M^2) i j) := by
  rw [show M^4 = M^2 * M^2 by noncomm_ring]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _=>?_
  rw [←(hh.pow 2).apply i j]
  simp [Complex.star_def, Complex.mul_re, Complex.normSq_apply]

def raw (r : Field) :=
  2 * (P r ^ 2) ^ 2 - (5 * Complex.normSq ((D r ^ 2) 0 0) +
    20 * Complex.normSq ((D r ^ 2) 0 1))

theorem raw_eq {u : Label → Fin 2 → ℂ} (hu : Units u) :
    sum5 raw (fromSpin u) = 120 * target (fromSpin u) := by
  simp only [target,trace_four _ (D_herm hu),sum5,raw,P_perm hu,square_perm hu,sum_sub_distrib]
  rw [pairs (fun i j => Complex.normSq ((D (fromSpin u)^2) i j))]
  simp [Fintype.card_perm,Label,Nat.factorial];ring

theorem of_orbit (h : ∀ u : Label → Fin 2 → ℂ, Units u → 0 ≤ sum5 raw (fromSpin u))
    {A : Matrix Label Label ℂ} (ha : A.PosSemidef) (hr : A.rank ≤ 2) : Bound A := by
  refine of_target (fun u hu => ?_) ha hr
  have hh := h u hu
  rw [raw_eq hu] at hh
  exact nonneg_of_mul_nonneg_right hh (by norm_num)

end Bapat.Five
#print axioms Bapat.Five.of_orbit
