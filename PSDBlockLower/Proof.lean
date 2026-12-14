import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# A sharp commuting bound and the failure for general blocks

Use dᵢ = xᵢ - t, where t is the mean, and absorb μ into the
nonnegative coefficients hᵢ = Hᵢ / μ. No division by the norm of d
is needed. The statement is valid for any finite index set.
-/

namespace BlockLower
open Finset
variable {ι : Type*} [Fintype ι]

private theorem nonnegMean (d h : ι → ℝ) (t : ℝ)
    (hs : ∑ i, d i = 0) (hh : ∀ i, 0 ≤ h i) (ht : 0 ≤ t) :
    ∑ i, d i ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (d i + h i * (d i + t)) ^ 2 := by
  classical
  let p (i : ι) := max (d i) 0
  let q (i : ι) := max (-d i) 0
  have sp : ∑ i, p i = ∑ i, q i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hs]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p,q]
    rcases le_total (d i) 0 with hi | hi
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]; ring
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]; ring
  have ss : ∑ i, d i ^ 2 = (∑ i, p i ^ 2) + ∑ i, q i ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [p,q]
    rcases le_total (d i) 0 with hi | hi
    · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi)]; ring
    · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi)]; ring
  have sp' : ∑ i, p i ^ 2 ≤ ∑ i, (d i + h i * (d i + t)) ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [p]
    rcases le_total (d i) 0 with hi | hi
    · rw [max_eq_right hi, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left hi]
      have hp := mul_nonneg (hh i) (add_nonneg hi ht)
      exact pow_le_pow_left₀ hi (le_add_of_nonneg_right hp) 2
  rw [ss]
  by_cases hn : ∃ j, d j < 0
  · obtain ⟨j, hj⟩ := hn
    have hpj : p j = 0 := max_eq_right hj.le
    have hzero (f : ι → ℝ) (hz : f j = 0) :
        ∑ i ∈ univ.erase j, f i = ∑ i, f i := by
      simpa only [hz, add_zero] using
        (Finset.sum_erase_add univ f (Finset.mem_univ j))
    have hsq := sq_sum_le_card_mul_sum_sq (s := univ.erase j) (f := p)
    rw [hzero p hpj, hzero (fun i => p i ^ 2) (by simp [hpj])] at hsq
    have hc : ((univ.erase j).card : ℝ) + 1 = Fintype.card ι := by
      exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ j)
    have hq := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := univ) (f := q) (fun i _ => le_max_right _ _)
    rw [← sp] at hq
    calc
      _ ≤ (∑ i, p i ^ 2) + ((univ.erase j).card : ℝ) * ∑ i, p i ^ 2 :=
        add_le_add_left (hq.trans hsq) _
      _ = (Fintype.card ι : ℝ) * ∑ i, p i ^ 2 := by rw [← hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left sp' (Nat.cast_nonneg _)
  · have hz (i : ι) : q i = 0 :=
      max_eq_right (neg_nonpos.mpr (le_of_not_gt (fun h' => hn ⟨i, h'⟩)))
    have hp := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := univ) (f := p) (fun i _ => le_max_right _ _)
    rw [sp] at hp
    simp only [hz, Finset.sum_const_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hp ⊢
    exact hp.trans (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- Sharp scalar bound, with denominator cleared. -/
theorem scalar (d h : ι → ℝ) (t : ℝ)
    (hs : ∑ i, d i = 0) (hh : ∀ i, 0 ≤ h i) :
    ∑ i, d i ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (d i + h i * (d i + t)) ^ 2 := by
  rcases le_total 0 t with ht | ht
  · exact nonnegMean d h t hs hh ht
  · have H := nonnegMean (fun i => -d i) h (-t)
      (by rw [sum_neg_distrib, hs, neg_zero]) hh (neg_nonneg.mpr ht)
    simpa only [← neg_add, mul_neg, neg_sq] using H

/-- A nonzero equality witness on m+1 scalar blocks, m ≥ 1. -/
theorem sharp (m : ℕ) (hm : 0 < m) :
    ∃ (d h : Option (Fin m) → ℝ) (t : ℝ),
      (∑ i, d i = 0) ∧ (∀ i, 0 ≤ h i) ∧
      0 < (∑ i, d i ^ 2) ∧
      (∑ i, d i ^ 2) = (Fintype.card (Option (Fin m)) : ℝ) *
        ∑ i, (d i + h i * (d i + t)) ^ 2 := by
  let d : Option (Fin m) → ℝ := fun a => Option.elim a (-(m : ℝ)) (fun _ => 1)
  let h : Option (Fin m) → ℝ := fun a => Option.elim a (m : ℝ) (fun _ => 0)
  refine ⟨d, h, m + 1, ?_, ?_, ?_, ?_⟩
  · simp [Fintype.sum_option, d]
  · intro i
    cases i <;> simp [h]
  · have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    simp [Fintype.sum_option, d]
    nlinarith [sq_nonneg (m : ℝ)]
  · simp [Fintype.sum_option, d, h]
    ring

/-- Complex scalar coordinates: no restriction on the phases of the test vector. -/
theorem complexScalar (d : ι → ℂ) (h : ι → ℝ) (t : ℂ)
    (hs : ∑ i, d i = 0) (hh : ∀ i, 0 ≤ h i) :
    ∑ i, Complex.normSq (d i) ≤ (Fintype.card ι : ℝ) *
      ∑ i, Complex.normSq (d i + h i * (d i + t)) := by
  have hr := scalar (fun i => (d i).re) h t.re
    (by rw [← Complex.re_sum, hs, Complex.zero_re]) hh
  have hi := scalar (fun i => (d i).im) h t.im
    (by rw [← Complex.im_sum, hs, Complex.zero_im]) hh
  simpa only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
    Finset.sum_add_distrib, mul_add, pow_two] using add_le_add hr hi

/-- Sum the sharp estimate in any common orthonormal eigenbasis. -/
theorem commonCoordinates {κ : Type*} [Fintype κ]
    (d : κ → ι → ℂ) (h : κ → ι → ℝ) (t : κ → ℂ)
    (hs : ∀ a, ∑ i, d a i = 0) (hh : ∀ a i, 0 ≤ h a i) :
    (∑ a, ∑ i, Complex.normSq (d a i)) ≤ (Fintype.card ι : ℝ) *
      ∑ a, ∑ i, Complex.normSq (d a i + h a i * (d a i + t a)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => complexScalar (d a) (h a) (t a) (hs a) (hh a)
end BlockLower

namespace BlockLower
open scoped InnerProductSpace ComplexConjugate Function
open Module.End Finset
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E]

/-- Commuting positive semidefinite operators have a common orthonormal
    basis with nonnegative real diagonal entries. -/
theorem jointBasis (T : ι → Module.End ℂ E)
    (hs : ∀ i, (T i).IsSymmetric)
    (hp : ∀ i (v : E), 0 ≤ (⟪v, T i v⟫_ℂ).re)
    (hc : Pairwise (Commute on T)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (h : Fin (Module.finrank ℂ E) → ι → ℝ),
      (∀ a i, 0 ≤ h a i) ∧
      ∀ a i (v : E), ⟪b a, T i v⟫_ℂ = h a i * ⟪b a, v⟫_ℂ := by
  classical
  let I := ∀ i, Eigenvalues (T i)
  let f (p : I) (i : ι) : ℂ := (p i).val
  let V (p : I) := ⨅ i, eigenspace (T i) (f p i)
  have hf : Function.Injective f := by
    intro x y h
    funext i
    exact Subtype.ext (congrFun h i)
  have hO : OrthogonalFamily ℂ (fun p : I => V p) (fun p => (V p).subtypeₗᵢ) :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs).comp hf
  have hV : DirectSum.IsInternal V := by
    rw [hO.isInternal_iff, Submodule.orthogonal_eq_bot_iff]
    apply top_unique
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hc]
    apply iSup_le
    intro χ x hx
    by_cases h0 : x = 0
    · rw [h0]; exact Submodule.zero_mem _
    have he (i : ι) := hasEigenvalue_of_hasEigenvector
      (show HasEigenvector (T i) (χ i) x from ⟨(Submodule.mem_iInf _).mp hx i,h0⟩)
    let p : I := fun i => ⟨χ i, he i⟩
    exact Submodule.mem_iSup_of_mem p (show x ∈ V p from hx)
  let b := hV.subordinateOrthonormalBasis rfl hO
  let χ (a : Fin (Module.finrank ℂ E)) := hV.subordinateOrthonormalBasisIndex rfl a hO
  have hb (a : Fin (Module.finrank ℂ E)) (i : ι) : b a ∈ eigenspace (T i) (f (χ a) i) :=
    (Submodule.mem_iInf _).mp (show b a ∈ V (χ a) from
      hV.subordinateOrthonormalBasis_subordinate rfl a hO) i
  have he (a : Fin (Module.finrank ℂ E)) (i : ι) : HasEigenvalue (T i) (f (χ a) i) :=
    (χ a i).property
  have hr a i : ((f (χ a) i).re : ℂ) = f (χ a) i :=
    RCLike.conj_eq_iff_re.mp ((hs i).conj_eigenvalue_eq_self (he a i))
  refine ⟨b, fun a i => (f (χ a) i).re, ?_, ?_⟩
  · intro a i
    apply eigenvalue_nonneg_of_nonneg (T := T i) _ (hp i)
    change HasEigenvalue (T i) ((f (χ a) i).re : ℂ)
    rw [hr]
    exact he a i
  · intro a i v
    rw [← hs i, mem_eigenspace_iff.mp (hb a i), inner_smul_left,
      (hs i).conj_eigenvalue_eq_self (he a i), hr]



/-- The mean shared by all blocks. -/
noncomputable def blockMean (x : ι → E) : E :=
  (Fintype.card ι : ℂ)⁻¹ • ∑ i, x i

/-- Sharp block estimate for arbitrary commuting PSD operators and μ>0.
    No common basis or pre-centered vector is required as an input. -/
theorem commuting [Nonempty ι] (T : ι → Module.End ℂ E)
    (hs : ∀ i, (T i).IsSymmetric)
    (hp : ∀ i (v : E), 0 ≤ (⟪v, T i v⟫_ℂ).re)
    (hc : Pairwise (Commute on T)) (x : ι → E) (μ : ℝ) (hμ : 0 < μ) :
    (∑ i, ‖(μ : ℂ) • (x i - blockMean x)‖ ^ 2) ≤ (Fintype.card ι : ℝ) *
      ∑ i, ‖T i (x i) + (μ : ℂ) • (x i - blockMean x)‖ ^ 2 := by
  obtain ⟨b,h,hh,hb⟩ := jointBasis T hs hp hc
  let d (i : ι) := (μ : ℂ) • (x i - blockMean x)
  have hmean : (Fintype.card ι) • blockMean x = ∑ i, x i := by
    have hne : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold blockMean
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hd : ∑ i, d i = 0 := by
    unfold d
    rw [← Finset.smul_sum, sum_sub_distrib, sum_const, card_univ, hmean, sub_self, smul_zero]
  have hz (j) : ∑ i, ⟪b j,d i⟫_ℂ = 0 := by rw [← inner_sum, hd, inner_zero_right]
  have H := commonCoordinates (fun j i => ⟪b j,d i⟫_ℂ)
    (fun j i => h j i / μ) (fun j => ⟪b j,(μ : ℂ) • blockMean x⟫_ℂ)
    hz (fun j i => div_nonneg (hh j i) hμ.le)
  have hcoord (j) (i) : ⟪b j,d i⟫_ℂ +
      ((h j i / μ : ℝ) : ℂ) * (⟪b j,d i⟫_ℂ + ⟪b j,(μ : ℂ) • blockMean x⟫_ℂ) =
      ⟪b j,T i (x i) + d i⟫_ℂ := by
    have hne : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have hsplit : d i + (μ : ℂ) • blockMean x = (μ : ℂ) • x i := by
      unfold d
      rw [← smul_add, sub_add_cancel]
    rw [← inner_add_right, hsplit, inner_smul_right _ (x i), inner_add_right, hb,
      Complex.ofReal_div, ← mul_assoc, div_mul_cancel₀ _ hne, add_comm]
  simp only [hcoord, Complex.normSq_eq_norm_sq] at H
  rw [Finset.sum_comm, Finset.sum_comm (s := univ) (t := univ)
    (f := fun j i => ‖⟪b j,T i (x i) + d i⟫_ℂ‖ ^ 2)] at H
  simpa only [OrthonormalBasis.sum_sq_norm_inner] using H

end BlockLower

namespace BlockLower.Plane
open Finset
noncomputable section

/- All norms below are Euclidean. On pairs we use an explicit inner product,
   not the default product norm. -/
def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Orthogonal projection onto the line through (1,a). -/
def proj (a : ℝ) : Module.End ℝ (ℝ × ℝ) where
  toFun x := ((x.1 + a * x.2) / (1 + a ^ 2), a * ((x.1 + a * x.2) / (1 + a ^ 2)))
  map_add' x y := by
    apply Prod.ext <;> simp <;> ring
  map_smul' c x := by
    apply Prod.ext <;> simp <;> ring

theorem proj_formula (a : ℝ) (x : ℝ × ℝ) :
    proj a x = ((x.1 + a * x.2) / (1 + a ^ 2), a * ((x.1 + a * x.2) / (1 + a ^ 2))) :=
  rfl

theorem proj_symmetric (a : ℝ) (x y : ℝ × ℝ) :
    dot x (proj a y) = dot (proj a x) y := by
  rw [proj_formula, proj_formula]
  unfold dot
  dsimp
  ring

theorem proj_psd (a : ℝ) (x : ℝ × ℝ) : 0 ≤ dot x (proj a x) := by
  rw [proj_formula]
  have h : 0 < 1 + a ^ 2 := by linarith [sq_nonneg a]
  calc
    0 ≤ (x.1 + a * x.2) ^ 2 / (1 + a ^ 2) := div_nonneg (sq_nonneg _) h.le
    _ = _ := by unfold dot; dsimp; ring

theorem proj_idempotent (a : ℝ) (x : ℝ × ℝ) :
    proj a (proj a x) = proj a x := by
  have h : 1 + a ^ 2 ≠ 0 := ne_of_gt (by linarith [sq_nonneg a])
  rw [proj_formula, proj_formula]
  apply Prod.ext <;> dsimp <;> field_simp <;> ring

variable {ι : Type*} [Fintype ι]

def mean (x : ι → ℝ × ℝ) : ℝ × ℝ :=
  ((∑ i, (x i).1) / Fintype.card ι, (∑ i, (x i).2) / Fintype.card ι)

def energy (x : ι → ℝ × ℝ) : ℝ := ∑ i, dot (x i) (x i)

def witness (s r c : ℝ) : ℝ × ℝ := (s + (1 + r ^ 2) * c, -(2 + r ^ 2) / r)

theorem witness_mean [Nonempty ι] (s : ι → ℝ) (r c : ℝ)
    (hc : ∑ i, s i = (Fintype.card ι : ℝ) * c) :
    mean (fun i => witness (s i) r c) = ((2 + r ^ 2) * c, -(2 + r ^ 2) / r) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, witness, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hc]
  apply Prod.ext <;> dsimp <;> apply (div_eq_iff hn).2 <;> ring

theorem witness_action (s r c : ℝ) (hs : s ^ 2 = 1) (hr : r ≠ 0) :
    proj (s * r) (witness s r c) = (c - s, s * r * (c - s)) := by
  have hp : 1 + r ^ 2 ≠ 0 := ne_of_gt (by linarith [sq_nonneg r])
  have h : (s + (1 + r ^ 2) * c + s * r * (-(2 + r ^ 2) / r)) / (1 + r ^ 2) =
      c - s := by field_simp; ring
  rw [proj_formula, mul_pow, hs, one_mul]
  unfold witness
  dsimp
  rw [h]

/-- For any choice of signs, the squared residual is exactly r² times
    the squared centered energy, with the common scale μ included. -/
theorem energy_identity [Nonempty ι] (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1)
    (r μ c : ℝ) (hr : r ≠ 0) (hc : ∑ i, s i = (Fintype.card ι : ℝ) * c) :
    let x := fun i => witness (s i) r c
    energy (fun i => μ • proj (s i * r) (x i) + μ • (x i - mean x)) =
      r ^ 2 * energy (fun i => μ • (x i - mean x)) := by
  dsimp only
  rw [witness_mean s r c hc]
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [witness_action _ _ _ (hs i) hr]
  have he : witness (s i) r c - ((2 + r ^ 2) * c, -(2 + r ^ 2) / r) = (s i - c, 0) := by
    apply Prod.ext <;> simp [witness]
    ring
  rw [he]
  simp [dot]
  calc
    _ = r ^ 2 * (s i ^ 2) * (μ * (s i - c) * (μ * (s i - c))) := by ring
    _ = _ := by rw [hs i]; ring

/-- Squared Frobenius distance to the common limiting projection. -/
theorem projection_distance (a : ℝ) :
    let u := proj a (1,0) - (1,0)
    let v := proj a (0,1)
    dot u u + dot v v = 2 * a ^ 2 / (1 + a ^ 2) := by
  have h : 1 + a ^ 2 ≠ 0 := ne_of_gt (by linarith [sq_nonneg a])
  simp [proj_formula, dot]
  field_simp
  ring

/-- For any fixed number of blocks ≥ 2 and any μ > 0, no t > 0 works,
    already for blocks μ times planar orthogonal projections. -/
theorem no_uniform_bound [Nontrivial ι] (μ t : ℝ) (hμ : 0 < μ) (ht : 0 < t) :
    ∃ (a : ι → ℝ) (x : ι → ℝ × ℝ),
      (∀ i, (a i)^2 < t) ∧
      0 < energy (fun i => μ • (x i - mean x)) ∧
      energy (fun i => μ • proj (a i) (x i) + μ • (x i - mean x)) <
        t * energy (fun i => μ • (x i - mean x)) := by
  classical
  obtain ⟨j, k, hjk⟩ := exists_pair_ne ι
  let s : ι → ℝ := fun i => if i = j then 1 else -1
  have hs (i : ι) : s i ^ 2 = 1 := by unfold s; split <;> norm_num
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let c := (∑ i, s i) / (Fintype.card ι : ℝ)
  have hc : ∑ i, s i = (Fintype.card ι : ℝ) * c :=
    (mul_div_cancel₀ _ hn).symm
  have hne : ∃ i, s i ≠ c := by
    by_contra! H
    have he := (H k).trans (H j).symm
    norm_num [s, Ne.symm hjk] at he
  let r := t / (1 + t)
  have hp : 0 < 1 + t := by linarith
  have hr : 0 < r := div_pos ht hp
  have hr1 : r < 1 := (div_lt_iff₀ hp).2 (by linarith)
  have hrt : r < t := (div_lt_iff₀ hp).2 (by nlinarith)
  have hrt' : r ^ 2 < t := by nlinarith
  let x := fun i => witness (s i) r c
  have hpos : 0 < energy (fun i => μ • (x i - mean x)) := by
    obtain ⟨i, hi⟩ := hne
    have he (l : ι) : μ • (x l - mean x) = (μ * (s l - c), 0) := by
      unfold x
      rw [witness_mean s r c hc]
      apply Prod.ext <;> simp [witness]
      ring_nf
      simp
    unfold energy
    simp only [he, dot, mul_zero, add_zero]
    apply Finset.sum_pos' (fun l _ => mul_self_nonneg _)
    exact ⟨i, mem_univ i, mul_self_pos.mpr (mul_ne_zero hμ.ne' (sub_ne_zero.mpr hi))⟩
  refine ⟨fun i => s i * r, x, ?_, hpos, ?_⟩
  · intro i
    rw [mul_pow, hs i, one_mul]
    exact hrt'
  exact (energy_identity s hs r μ c hr.ne' hc).trans_lt (mul_lt_mul_of_pos_right hrt' hpos)

/-- A symmetric PSD family for which the proposed quadratic-form order
    fails strictly, with centering and Euclidean norms expanded. -/
theorem counterexample [Nontrivial ι] (μ t : ℝ) (hμ : 0 < μ) (ht : 0 < t) :
    ∃ (H : ι → Module.End ℝ (ℝ × ℝ)) (x : ι → ℝ × ℝ),
      (∀ i u v, dot u (H i v) = dot (H i u) v) ∧
      (∀ i u, 0 ≤ dot u (H i u)) ∧
      0 < energy (fun i => μ • (x i - mean x)) ∧
      energy (fun i => H i (x i) + μ • (x i - mean x)) <
        t * energy (fun i => μ • (x i - mean x)) := by
  obtain ⟨a, x, _, hx, hfail⟩ := no_uniform_bound (ι := ι) μ t hμ ht
  refine ⟨fun i => μ • proj (a i), x, ?_, ?_, hx, hfail⟩
  · intro i u v
    change dot u (μ • proj (a i) v) = dot (μ • proj (a i) u) v
    calc
      _ = μ * dot u (proj (a i) v) := by simp [dot]; ring
      _ = μ * dot (proj (a i) u) v := by rw [proj_symmetric]
      _ = _ := by simp [dot]; ring
  · intro i u
    change 0 ≤ dot u (μ • proj (a i) u)
    have e : dot u (μ • proj (a i) u) = μ * dot u (proj (a i) u) := by
      simp [dot]; ring
    rw [e]
    exact mul_nonneg hμ.le (proj_psd _ _)

end
end BlockLower.Plane

namespace BlockLower
open scoped InnerProductSpace

/-- The loss from a relative perturbation is quadratic in its size. -/
theorem perturbation_identity (w u ρ : ℝ) :
    (w - ρ * u) ^ 2 = (1 - ρ ^ 2) * (w ^ 2 - u ^ 2) + (u - ρ * w) ^ 2 := by
  ring

/-- Pointwise form: set y = Mx for an orthogonal projection M, and z = Hx.
    Neither a block decomposition nor a commutation hypothesis is needed. -/
theorem relative_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) (c μ ρ : ℝ) (hc : 0 < c) (hμ : 0 < μ) (hρ : ρ < 1)
    (hy : ⟪x, y⟫_ℝ = ‖y‖ ^ 2) (hz : ‖z - c • x‖ ≤ ρ * (c * ‖x‖)) :
    (1 - ρ ^ 2) * (2 * c * μ + μ ^ 2) * ‖y‖ ^ 2 ≤ ‖z + μ • y‖ ^ 2 := by
  let u := c * ‖x‖
  let w := ‖c • x + μ • y‖
  have hsq : w ^ 2 - u ^ 2 = (2 * c * μ + μ ^ 2) * ‖y‖ ^ 2 := by
    unfold w u
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hy,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hc, abs_of_pos hμ]
    ring
  have hu : 0 ≤ u := mul_nonneg hc.le (norm_nonneg x)
  have hw : 0 ≤ w := norm_nonneg _
  have huw : u ≤ w := by
    have h : 0 ≤ (2 * c * μ + μ ^ 2) * ‖y‖ ^ 2 :=
      mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc.le) hμ.le)
        (sq_nonneg _)) (sq_nonneg _)
    nlinarith
  have hlo : 0 ≤ w - ρ * u := sub_nonneg.mpr
    ((mul_le_of_le_one_left hu hρ.le).trans huw)
  have hhi : w - ρ * u ≤ ‖z + μ • y‖ := by
    have h := norm_add_le (z + μ • y) (c • x - z)
    rw [show z + μ • y + (c • x - z) = c • x + μ • y by abel, norm_sub_rev] at h
    exact sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl hz))
  calc
    _ = (1 - ρ ^ 2) * (w ^ 2 - u ^ 2) := by rw [hsq]; ring
    _ ≤ (w - ρ * u) ^ 2 := by
      rw [perturbation_identity]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ hlo hhi 2

end BlockLower

namespace BlockLower.Plane
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

def pairing (x y : ι → ℝ × ℝ) : ℝ := ∑ i, dot (x i) (y i)

def M (x : ι → ℝ × ℝ) : ι → ℝ × ℝ := fun i => x i - mean x

def applySum (H : ι → Module.End ℝ (ℝ × ℝ)) (μ : ℝ) (x : ι → ℝ × ℝ) :
    ι → ℝ × ℝ := fun i => H i (x i) + μ • M x i

theorem centered_symmetric (x y : ι → ℝ × ℝ) :
    pairing x (M y) = pairing (M x) y := by
  have h : ∑ i, dot (x i) (mean y) = ∑ i, dot (mean x) (y i) := by
    simp only [dot, mean, sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have h₁ (i : ι) : dot (x i) (M y i) = dot (x i) (y i) - dot (x i) (mean y) := by
    simp [dot, M]
    ring
  have h₂ (i : ι) : dot (M x i) (y i) = dot (x i) (y i) - dot (mean x) (y i) := by
    simp [dot, M]
    ring
  simp only [pairing, h₁, h₂, sum_sub_distrib, h]

theorem applySum_symmetric (H : ι → Module.End ℝ (ℝ × ℝ))
    (hs : ∀ i u v, dot u (H i v) = dot (H i u) v) (μ : ℝ) (x y : ι → ℝ × ℝ) :
    pairing x (applySum H μ y) = pairing (applySum H μ x) y := by
  have h₁ (i : ι) : dot (x i) (applySum H μ y i) =
      dot (H i (x i)) (y i) + μ * dot (x i) (M y i) := by
    rw [← hs]
    simp [dot, applySum]
    ring
  have h₂ (i : ι) : dot (applySum H μ x i) (y i) =
      dot (H i (x i)) (y i) + μ * dot (M x i) (y i) := by
    simp [dot, applySum]
    ring
  have h := centered_symmetric x y
  unfold pairing at h ⊢
  simp only [h₁, h₂, sum_add_distrib, ← Finset.mul_sum, h]

/-- The original square-order comparison fails as a quadratic form, with both
    compositions evaluated on the same vector. -/
theorem square_counterexample [Nontrivial ι] (μ t : ℝ) (hμ : 0 < μ) (ht : 0 < t) :
    ∃ (H : ι → Module.End ℝ (ℝ × ℝ)) (x : ι → ℝ × ℝ),
      (∀ i u v, dot u (H i v) = dot (H i u) v) ∧
      (∀ i u, 0 ≤ dot u (H i u)) ∧
      pairing x (applySum H μ (applySum H μ x)) < t * μ ^ 2 * pairing x (M (M x)) := by
  obtain ⟨H,x,hs,hp,_,hf⟩ := counterexample (ι := ι) μ t hμ ht
  refine ⟨H, x, hs, hp, ?_⟩
  rw [applySum_symmetric H hs, centered_symmetric, mul_assoc]
  have e : energy (fun i => μ • (x i - mean x)) = μ ^ 2 * pairing (M x) (M x) := by
    unfold energy pairing
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [M,dot]
    ring
  rw [e] at hf
  exact hf

end
end BlockLower.Plane

namespace BlockLower.Plane

/-- Exact two-block illustration, valid at integer q without any division.
    For the two signs s = ±1, (sq,0) is the deviation from the mean. -/
theorem integer_example (s q : ℝ) (hs : s ^ 2 = 1) :
    let B := fun x : ℝ × ℝ => (q ^ 2 * x.1 + s * q * x.2, s * q * x.1 + x.2)
    (∀ x, dot x (B x) = (s * q * x.1 + x.2) ^ 2) ∧
    B (s * q, -(q ^ 2 + 1)) + (s * q, 0) = (0, -1) := by
  dsimp only
  constructor
  · intro x
    unfold dot
    dsimp
    linear_combination -(q^2*x.1^2) * hs
  · apply Prod.ext
    · simp; ring
    · simp
      linear_combination q^2 * hs

end BlockLower.Plane

namespace BlockLower.Plane
open Finset
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A strict failure is stable under a sufficiently small diagonal shift. -/
theorem small_shift (a b gap : ℝ) (hg : 0 < gap) :
    ∃ ε : ℝ, 0 < ε ∧ ε * a + ε ^ 2 * b < gap := by
  let d := gap + 1 + |a| + |b|
  have hd : gap < d := by unfold d; linarith [abs_nonneg a, abs_nonneg b]
  have hp := hg.trans hd
  let ε := gap / d
  have hε : 0 < ε := div_pos hg hp
  have h1 : ε < 1 := (div_lt_iff₀ hp).2 (by simpa using hd)
  have h2 : ε ^ 2 ≤ ε := by nlinarith
  refine ⟨ε, hε, ?_⟩
  calc
    _ ≤ ε * |a| + ε ^ 2 * |b| := add_le_add
      (mul_le_mul_of_nonneg_left (le_abs_self _) hε.le)
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg ε))
    _ ≤ ε * |a| + ε * |b| := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
    _ = ε * (|a| + |b|) := by ring
    _ < ε * d := mul_lt_mul_of_pos_left (by unfold d; linarith) hε
    _ = gap := div_mul_cancel₀ _ hp.ne'

theorem shift_energy (z x : ι → ℝ × ℝ) (ε : ℝ) :
    energy (fun i => z i + ε • x i) =
      energy z + (ε * (∑ i, 2 * dot (z i) (x i)) + ε ^ 2 * energy x) := by
  unfold energy
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [dot]
  ring

/-- A plane followed by any number of extra coordinates. -/
abbrev Space (κ : Type*) := (ℝ × ℝ) × (κ → ℝ)

def innerP (u v : Space κ) : ℝ := dot u.1 v.1 + ∑ j, u.2 j * v.2 j

def meanP (x : ι → Space κ) : Space κ :=
  (mean (fun i => (x i).1), fun j => (∑ i, (x i).2 j) / Fintype.card ι)

def energyP (x : ι → Space κ) : ℝ := ∑ i, innerP (x i) (x i)

def extend (H : Module.End ℝ (ℝ × ℝ)) (ε : ℝ) : Module.End ℝ (Space κ) where
  toFun u := (H u.1 + ε • u.1, ε • u.2)
  map_add' u v := by
    apply Prod.ext <;> simp [smul_add]
    abel
  map_smul' c u := by
    apply Prod.ext <;> simp [smul_add, smul_comm ε c]

theorem innerP_pos (u : Space κ) (hu : u ≠ 0) : 0 < innerP u u := by
  have hn (j : κ) : 0 ≤ u.2 j * u.2 j := mul_self_nonneg _
  unfold innerP dot
  by_cases h : u.1.1 = 0
  · by_cases h' : u.1.2 = 0
    · have hex : ∃ j, u.2 j ≠ 0 := by
        by_contra! hall
        apply hu
        exact Prod.ext (Prod.ext h h') (funext hall)
      obtain ⟨j, hj⟩ := hex
      have ht : 0 < ∑ k, u.2 k * u.2 k :=
        Finset.sum_pos' (fun k _ => hn k) ⟨j, mem_univ j, mul_self_pos.mpr hj⟩
      simpa [h, h'] using ht
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h'))
        (sum_nonneg fun j _ => hn j)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _))
      (sum_nonneg fun j _ => hn j)

theorem extend_left (H : Module.End ℝ (ℝ × ℝ)) (ε : ℝ) (u v : Space κ) :
    innerP (extend H ε u) v = dot (H u.1) v.1 + ε * innerP u v := by
  change innerP (H u.1 + ε • u.1, ε • u.2) v = _
  simp only [innerP, dot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]
  ring

theorem innerP_comm (u v : Space κ) : innerP u v = innerP v u := by
  simp only [innerP, dot, mul_comm]

theorem extend_right (H : Module.End ℝ (ℝ × ℝ)) (ε : ℝ) (u v : Space κ) :
    innerP u (extend H ε v) = dot u.1 (H v.1) + ε * innerP u v := by
  rw [innerP_comm, extend_left, innerP_comm v u]
  unfold dot
  ring

def embed (u : ℝ × ℝ) : Space κ := (u, 0)

omit [Fintype κ] in
theorem mean_embed (x : ι → ℝ × ℝ) :
    meanP (fun i => embed (κ := κ) (x i)) = embed (mean x) := by
  apply Prod.ext
  · rfl
  · funext j
    simp [meanP, embed]

theorem energy_embed (x : ι → ℝ × ℝ) :
    energyP (fun i => embed (κ := κ) (x i)) = energy x := by
  simp [energyP, innerP, embed, energy]

/-- Strictly positive definite blocks in every dimension 2 + card κ. -/
theorem positive_definite_counterexample [Nontrivial ι]
    (μ t : ℝ) (hμ : 0 < μ) (ht : 0 < t) :
    ∃ (H : ι → Module.End ℝ (Space κ)) (x : ι → Space κ),
      (∀ i u v, innerP u (H i v) = innerP (H i u) v) ∧
      (∀ i u, u ≠ 0 → 0 < innerP u (H i u)) ∧
      0 < energyP (fun i => μ • (x i - meanP x)) ∧
      energyP (fun i => H i (x i) + μ • (x i - meanP x)) <
        t * energyP (fun i => μ • (x i - meanP x)) := by
  obtain ⟨H,x,hs,hp,hx,hf⟩ := counterexample (ι := ι) μ t hμ ht
  let d := fun i => μ • (x i - mean x)
  let z := fun i => H i (x i) + d i
  obtain ⟨ε, hε, he⟩ := small_shift (∑ i, 2 * dot (z i) (x i)) (energy x)
    (t * energy d - energy z) (sub_pos.mpr hf)
  refine ⟨fun i => extend (H i) ε, fun i => embed (x i), ?_, ?_, ?_, ?_⟩
  · intro i u v
    rw [extend_right, extend_left, hs]
  · intro i u hu
    rw [extend_right]
    exact add_pos_of_nonneg_of_pos (hp _ _) (mul_pos hε (innerP_pos _ hu))
  · rw [mean_embed]
    have h (i : ι) : μ • (embed (κ := κ) (x i) - embed (mean x)) = embed (d i) := by
      apply Prod.ext <;> simp [embed,d]
    simp only [h, energy_embed]
    exact hx
  · rw [mean_embed]
    have h (i : ι) : μ • (embed (κ := κ) (x i) - embed (mean x)) = embed (d i) := by
      apply Prod.ext <;> simp [embed,d]
    have hz (i : ι) : extend (H i) ε (embed (κ := κ) (x i)) + embed (d i) =
        embed (z i + ε • x i) := by
      change (H i (x i) + ε • x i, ε • (0 : κ → ℝ)) + embed (d i) = _
      apply Prod.ext <;> simp [embed, z]
      abel
    simp only [h, hz, energy_embed, shift_energy]
    linarith

end
end BlockLower.Plane
