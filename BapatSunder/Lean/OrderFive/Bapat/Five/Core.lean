import Bapat.Spinors

/-! # The five-vector case: a polynomial criterion on Bloch vectors

We use 16 as the common multiplier for F and p so that the local
polynomials have integer coefficients. Only two entries of D²
need be squared after averaging over all labelings. -/
open Finset Polynomial Topology Filter Matrix Equiv BigOperators ComplexConjugate
open scoped Matrix ComplexOrder

noncomputable section
namespace Bapat.Five

private theorem lin_mul0 (p : ℂ[X]) (x : Two) (b : Fin 2) :
    (p * lin x b).coeff 0 = p.coeff 0 * x 0 b := by
  rw [lin, mul_add, ← mul_assoc, Polynomial.coeff_add, coeff_mul_X_zero, coeff_mul_C, add_zero]

private theorem lin_mul1 (p : ℂ[X]) (x : Two) (b : Fin 2) (k : ℕ) :
    (p * lin x b).coeff (k+1) = p.coeff (k+1) * x 0 b + p.coeff k * x 1 b := by
  rw [lin, mul_add, ← mul_assoc, Polynomial.coeff_add, coeff_mul_X, coeff_mul_C, coeff_mul_C]

private theorem shift (p : ℂ[X]) (x : Two) (b : Fin 2) (k : ℕ) :
    p * (lin x b)^(k+1) = (p * (lin x b)^k) * lin x b := by
  rw [pow_succ, mul_assoc]



theorem diagonal4 (x : Two) : diagonalSum 4 x =
    (5 * tr2 x ^4 + 10 * pair2 x x * tr2 x ^2 + pair2 x x ^2) / 16 := by
  simp only [diagonalSum, sum_range_succ, sum_range_zero, Nat.reduceSub, shift,
    pow_zero, mul_one, lin_mul1, lin_mul0]
  simp only [pow_zero, mul_one, pow_succ, lin_mul1, lin_mul0, coeff_one, Nat.succ_ne_zero,
    if_false, if_true, tr2, pair2]
  ring

def moments4 (M : Fin 4 → Two) : ℂ :=
  (5 * tr2 (M 0) * tr2 (M 1) * tr2 (M 2) * tr2 (M 3) +
   10 * pair2 (M 0) (M 1) * tr2 (M 2) * tr2 (M 3) +
   pair2 (M 0) (M 1) * pair2 (M 2) (M 3)) / 16

set_option maxHeartbeats 1800000 in
def momentForm4 : AForm (Fin 4) where
  toMultilinearMap := MultilinearMap.mk' moments4 (by
    intro M i x y
    fin_cases i <;>
      simp [moments4, Function.update_apply, tr2_add, pair2_add_left, pair2_add_right] <;> ring) (by
    intro M i c x
    fin_cases i <;>
      simp [moments4, Function.update_apply, tr2_smul, pair2_smul_left, pair2_smul_right] <;> ring)
  cont := by
    change Continuous moments4
    unfold moments4 tr2 pair2
    fun_prop

theorem moment_formula4 (M : Fin 4 → Two) :
    expand2 M = ∑ σ : Perm (Fin 4), moments4 (fun i => M (σ i)) := by
  have h := polarize ((Nat.factorial 4 : ℂ) • momentForm4) M (by
    intro x
    rw [expand_diag, Fintype.card_fin, diagonal4]
    change _ = (Nat.factorial 4 : ℂ) * moments4 (fun _ => x)
    unfold moments4
    ring)
  change _ = ∑ σ : Perm (Fin 4), (Nat.factorial 4 : ℂ) * moments4 (fun i => M (σ i)) at h
  rw [← mul_sum] at h
  exact mul_left_cancel₀ (by positivity : (Nat.factorial 4 : ℂ) ≠ 0) h



def erased (u : Fin 5 → Fin 2 → ℂ) (i j : Fin 5) (k : Fin 4) : Two :=
  let a := j.succAbove k
  if a = i then p2mul (u i) (u j) else p2 (u a)

theorem expand_F (u : Fin 5 → Fin 2 → ℂ) (hu : Units u) (i j : Fin 5) :
    F (gram u) i j = expand2 (erased u i j) := by
  let p := Equiv.swap i j
  have h := F_relabel (gram u) p (1 : Perm (Fin 5)) j j
  rw [F_eq_minor] at h
  have hp : p j = i := by simp [p]
  simp only [Matrix.submatrix_apply, hp, Equiv.Perm.one_apply, Matrix.submatrix_submatrix,
    Function.comp_def] at h
  rw [← h]
  let M := fun k : Fin 4 => outer2 (u (j.succAbove k)) (u (p (j.succAbove k)))
  have hM : (Matrix.submatrix (gram u) (fun k => p (j.succAbove k))
      (fun k => j.succAbove k)).permanent = expand2 M :=
    (expand_outer (fun k => u (p (j.succAbove k))) (fun k => u (j.succAbove k))).symm
  rw [hM]
  by_cases hij : i = j
  · rw [hij, hu, one_mul]
    congr 1
    funext k
    simp [M,p,erased,Fin.succAbove_ne,p2,hij]
  · have hex : ∃! k, j.succAbove k = i := by
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij
      exact ⟨k,hk,fun k' hk' => Fin.succAbove_right_injective (hk'.trans hk.symm)⟩
    rw [← expand_smul_if M _ _ hex]
    congr 1
    funext k
    by_cases he : j.succAbove k = i
    · simp [erased, M, p, he, p2mul, gram, dotProduct]
    · have hj := Fin.succAbove_ne j k
      simp [erased, M, p, he, p2, Equiv.swap_apply_of_ne_of_ne he hj]

theorem F_moments (u : Fin 5 → Fin 2 → ℂ) (hu : Units u) (i j : Fin 5) :
    F (gram u) i j = ∑ σ : Perm (Fin 4), moments4 (fun k => erased u i j (σ k)) := by
  rw [expand_F u hu i j, moment_formula4]


abbrev Label := Fin 5
abbrev Field := Label → Fin 3 → ℝ
def UnitField (r : Field) := ∀ i, dot3 (r i) (r i) = 1
def fromSpin (u : Label → Fin 2 → ℂ) : Field := fun i => bloch (u i)

def tau (r : Field) (i j a : Label) : ℂ :=
  if a = i then (1+(dot3 (r i) (r j) : ℂ))/2 else 1

def joined (r : Field) (i j b : Label) : ℂ :=
  ((dot3 (r i) (r b) : ℂ) + dot3 (r j) (r b) + Complex.I * vol3 (r i) (r j) (r b))/2

def rho (r : Field) (i j a b : Label) : ℂ :=
  if a = i then joined r i j b else if b = i then joined r i j a else dot3 (r a) (r b)


def localD (r : Field) (i j : Label) (π : Perm (Fin 4)) : ℂ :=
  let a := fun k => j.succAbove (π k)
  let t := fun k => tau r i j (a k)
  let d := fun k l => rho r i j (a k) (a l)
  5*t 0*t 1*t 2*t 3 + 10*d 0 1*t 2*t 3 + d 0 1*d 2 3

def D (r : Field) : Matrix Label Label ℂ :=
  Matrix.of fun i j => ∑ π, localD r i j π

def P (r : Field) : ℝ := (∑ j, D r 0 j).re

theorem fromSpin_unit {u : Label → Fin 2 → ℂ} (hu : Units u) :
    UnitField (fromSpin u) := hu.bloch_unit

theorem tau_eq {u : Label → Fin 2 → ℂ} (hu : Units u) (i j : Label) (k : Fin 4) :
    tr2 (erased u i j k) = tau (fromSpin u) i j (j.succAbove k) := by
  simp only [erased, tau, fromSpin]
  split_ifs
  · rw [p2mul_eq, hu.pauli i, hu.pauli j, tr_pauli]
  · exact p2_tr hu _

theorem rho_eq {u : Label → Fin 2 → ℂ} (hu : Units u) (i j : Label)
    {k l : Fin 4} (hkl : k ≠ l) :
    pair2 (erased u i j k) (erased u i j l) =
      rho (fromSpin u) i j (j.succAbove k) (j.succAbove l) := by
  simp only [erased,rho,joined,fromSpin]
  split_ifs with ha hb hc
  · exact (hkl (Fin.succAbove_right_injective (ha.trans hb.symm))).elim
  · rw [p2mul_eq, hu.pauli i, hu.pauli j, hu.pauli, triple_pauli]
  · rw [pair2_comm,p2mul_eq, hu.pauli i, hu.pauli j, hu.pauli, triple_pauli]
  · rw [hu.pauli,hu.pauli,dot_pauli]

theorem D_eq {u : Label → Fin 2 → ℂ} (hu : Units u) :
    D (fromSpin u) = (16 : ℂ) • F (gram u) := by
  ext i j
  have h (π : Perm (Fin 4)) :
      moments4 (fun k => erased u i j (π k)) = localD (fromSpin u) i j π / 16 := by
    simp only [moments4,localD,tau_eq hu,rho_eq hu i j (π.injective.ne (by decide : (0:Fin 4) ≠ 1)),
      rho_eq hu i j (π.injective.ne (by decide : (2:Fin 4) ≠ 3)),one_mul]
  simp only [D,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,F_moments u hu,h, ← sum_div]
  ring


theorem P_eq {u : Label → Fin 2 → ℂ} (hu : Units u) :
    P (fromSpin u) = 16 * (gram u).permanent.re := by
  simp [P,D_eq hu,←mul_sum,F_sum_row]

def target (r : Field) := 2 * P r ^ 4 - ((D r ^ 4).trace).re

theorem target_eq {u : Label → Fin 2 → ℂ} (hu : Units u) :
    target (fromSpin u) = 16^4 * (2 * (gram u).permanent.re ^ 4 - ((F (gram u) ^ 4).trace).re) := by
  simp only [target, D_eq hu, P_eq hu, _root_.smul_pow, Matrix.trace_smul,smul_eq_mul]
  norm_num [Complex.mul_re]
  ring

def moment (A : Matrix Label Label ℂ) : Prop := ((F A ^ 4).trace).re ≤ 2 * A.permanent.re ^ 4

theorem moment_of_unit
    (h : ∀ u : Label → Fin 2 → ℂ, Units u → 0 ≤ target (fromSpin u))
    {A : Matrix Label Label ℂ} (ha : A.PosSemidef) (hr : A.rank ≤ 2) :
    moment A := by
  obtain ⟨u,rfl⟩ := exists_gram ha hr
  by_cases hu : ∀ i, u i ≠ 0
  · obtain ⟨d,hd,hv⟩ := normalize_exists hu
    have scale_pos : 0 < scaleFactor d := by
      rw [scaleFactor, ← star_prod]
      exact star_mul_self_pos (IsUnit.isRegular
        (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))))
    have hs := Complex.pos_iff.mp scale_pos
    have hs' : scaleFactor d = ((scaleFactor d).re : ℂ) :=
      (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hs.2.symm)).symm
    have ht := h _ hv
    rw [target_eq hv, F_scale, permanent_scale, _root_.smul_pow, Matrix.trace_smul, hs'] at ht
    unfold moment
    apply le_of_mul_le_mul_left _ (show 0 < (scaleFactor d).re ^ 4 from pow_pos hs.1 _)
    simp only [smul_eq_mul, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_pow] at ht
    have hh := sub_nonneg.mp (nonneg_of_mul_nonneg_right ht (by norm_num))
    exact hh.trans_eq (mul_left_comm _ _ _)
  · push_neg at hu
    obtain ⟨i,hi⟩ := hu
    obtain ⟨hp,hf⟩ := gram_zero_col hi
    simp [moment,hp,hf]

theorem of_moment {A : Matrix Label Label ℂ} (ha : A.PosSemidef) (hr : A.rank ≤ 2)
    (ht : moment A) : Bound A := by
  obtain ⟨u,rfl⟩ := exists_gram ha hr
  by_cases hu : ∀ i, u i ≠ 0
  · have hp := Complex.pos_iff.mp (permanent_gram_pos hu)
    have hc : ((gram u).permanent.re : ℂ) = (gram u).permanent :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr hp.2.symm)
    unfold Bound
    rw [←hc]
    apply fourth_moment_bound hp.1.le (F_posSemidef u) _ ht
    refine ⟨fun _ => 1,by intro h; exact one_ne_zero (congrFun h (0:Label)),?_⟩
    rw [hc, F_mulVec_one]
    ext i; simp
  · push_neg at hu
    obtain ⟨i,hi⟩ := hu
    exact Bound_of_zero_col hi

theorem of_target
    (h : ∀ u : Label → Fin 2 → ℂ, Units u → 0 ≤ target (fromSpin u))
    {A : Matrix Label Label ℂ} (ha : A.PosSemidef) (hr : A.rank ≤ 2) : Bound A :=
  of_moment ha hr (moment_of_unit h ha hr)

end Bapat.Five

#print axioms Bapat.Five.D_eq
#print axioms Bapat.Five.of_target
