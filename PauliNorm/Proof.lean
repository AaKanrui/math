import Mathlib.Data.Matrix.Notation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Sorting can increase the Pauli norm

The one-bit block decomposition below computes Pauli coefficients directly
for arbitrary complex matrices. Its normalization is kept separate so that
all diagonal certificates use only integer arithmetic.
-/

namespace PauliNorm
open Finset
noncomputable section

abbrev Entries := ℕ → ℕ → ℂ

/-- First strip off the low qubit. For a 2 × 2 block [[a,b],[c,d]],
twice its coefficients in I,Z,X,Y order are a+d, a-d, b+c, i(b-c).
Recurse on their high-bit indices; divide the resulting mass by 2^n. -/
def coeffMass : ℕ → Entries → ℝ
  | 0, A => ‖A 0 0‖
  | n + 1, A =>
      coeffMass n (fun i j => A (2*i) (2*j) + A (2*i+1) (2*j+1)) +
      coeffMass n (fun i j => A (2*i) (2*j) - A (2*i+1) (2*j+1)) +
      coeffMass n (fun i j => A (2*i) (2*j+1) + A (2*i+1) (2*j)) +
      coeffMass n (fun i j => Complex.I * (A (2*i) (2*j+1) - A (2*i+1) (2*j)))

def pNorm (n : ℕ) (A : Entries) : ℝ := coeffMass n A / 2^n


/-- The local extraction rule is the inverse of the Pauli linear
combination. Here i denotes the imaginary unit. -/
theorem reconstruct (a b c d : ℂ) :
    let u := a+d
    let z := a-d
    let x := b+c
    let y := Complex.I * (b-c)
    (u+z)/2 = a ∧ (x-Complex.I*y)/2 = b ∧
    (x+Complex.I*y)/2 = c ∧ (u-z)/2 = d := by
  dsimp
  rw [← mul_assoc Complex.I Complex.I, Complex.I_mul_I]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Enumerate all Pauli coefficients multiplied by the dimension. -/
def scaledCoeffs : ℕ → Entries → List ℂ
  | 0, A => [A 0 0]
  | n+1, A =>
      scaledCoeffs n (fun i j => A (2*i) (2*j) + A (2*i+1) (2*j+1)) ++
      scaledCoeffs n (fun i j => A (2*i) (2*j) - A (2*i+1) (2*j+1)) ++
      scaledCoeffs n (fun i j => A (2*i) (2*j+1) + A (2*i+1) (2*j)) ++
      scaledCoeffs n (fun i j => Complex.I * (A (2*i) (2*j+1) - A (2*i+1) (2*j)))

theorem coefficient_formula (n : ℕ) (A : Entries) :
    ((scaledCoeffs n A).map (fun z => ‖z‖)).sum = coeffMass n A := by
  induction n generalizing A with
  | zero => simp [scaledCoeffs, coeffMass]
  | succ n ih => simp only [scaledCoeffs, List.map_append, List.sum_append, ih, coeffMass, add_assoc]

/-- Entries outside the finite matrix square cannot affect the norm. -/
theorem coeff_congr (n : ℕ) (A B : Entries)
    (h : ∀ i j, i < 2^n → j < 2^n → A i j = B i j) :
    coeffMass n A = coeffMass n B := by
  induction n generalizing A B with
  | zero => rw [coeffMass, coeffMass, h 0 0 (by decide) (by decide)]
  | succ n ih =>
    rw [pow_succ'] at h
    rw [coeffMass, coeffMass]
    congr 1
    · congr 1
      · congr 1
        · apply ih
          intro i j hi hj
          rw [h (2*i) (2*j) (by omega) (by omega), h (2*i+1) (2*j+1) (by omega) (by omega)]
        · apply ih
          intro i j hi hj
          rw [h (2*i) (2*j) (by omega) (by omega), h (2*i+1) (2*j+1) (by omega) (by omega)]
      · apply ih
        intro i j hi hj
        rw [h (2*i) (2*j+1) (by omega) (by omega), h (2*i+1) (2*j) (by omega) (by omega)]
    · apply ih
      intro i j hi hj
      rw [h (2*i) (2*j+1) (by omega) (by omega), h (2*i+1) (2*j) (by omega) (by omega)]

theorem zero_mass (n : ℕ) : coeffMass n (fun _ _ => 0) = 0 := by
  induction n with
  | zero => simp [coeffMass]
  | succ n ih => simp [coeffMass, ih]

private theorem split_sum (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2*m), f j = ∑ j ∈ range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, h, sum_range_succ, add_assoc]

private theorem pair_bound (a b : ℂ) :
    2 * ‖a‖ ≤ ‖a+b‖ + ‖a-b‖ ∧ 2 * ‖b‖ ≤ ‖a+b‖ + ‖a-b‖ := by
  have ha := norm_add_le (a+b) (a-b)
  have hb := norm_sub_le (a+b) (a-b)
  rw [show a+b+(a-b) = 2*a by ring, norm_mul, Complex.norm_ofNat] at ha
  rw [show a+b-(a-b) = 2*b by ring, norm_mul, Complex.norm_ofNat] at hb
  exact ⟨ha, hb⟩

/-- A row-sum certificate bounds the modulus of every eigenvalue. -/
theorem row_bound (n : ℕ) (A : Entries) (i : ℕ) (hi : i < 2^n) :
    (2:ℝ)^n * (∑ j ∈ range (2^n), ‖A i j‖) ≤ coeffMass n A := by
  induction n generalizing i A with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this, coeffMass]
  | succ n ih =>
    rw [pow_succ'] at hi
    let r := i / 2
    have hr : r < 2^n := by dsimp [r]; omega
    have hp : i = 2*r ∨ i = 2*r+1 := by dsimp [r]; omega
    let E : Entries := fun x y => A (2*x) (2*y) + A (2*x+1) (2*y+1)
    let Z : Entries := fun x y => A (2*x) (2*y) - A (2*x+1) (2*y+1)
    let X : Entries := fun x y => A (2*x) (2*y+1) + A (2*x+1) (2*y)
    let Y : Entries := fun x y => Complex.I * (A (2*x) (2*y+1) - A (2*x+1) (2*y))
    rw [pow_succ', pow_succ', split_sum, mul_comm (2:ℝ), mul_assoc, Finset.mul_sum]
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add (ih E r hr) (ih Z r hr))
      (ih X r hr)) (ih Y r hr))
    rw [← mul_add, ← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro j _
    have h₁ := pair_bound (A (2*r) (2*j)) (A (2*r+1) (2*j+1))
    have h₂ := pair_bound (A (2*r) (2*j+1)) (A (2*r+1) (2*j))
    dsimp [E,Z,X,Y]
    rw [norm_mul, Complex.norm_I, one_mul]
    rcases hp with hi' | hi' <;> rw [hi'] <;> linarith

/-- A finite matrix and a total array agreeing on its square describe
the same n-qubit operator. -/
abbrev Square (n : ℕ) := Matrix (Fin (2^n)) (Fin (2^n)) ℂ

def restrictTo (n : ℕ) (A : Entries) : Square n :=
  Matrix.of (fun i j => A i.val j.val)

private theorem row_bound_fin (n : ℕ) (A : Entries) (i : Fin (2^n)) :
    ∑ j, ‖restrictTo n A i j‖ ≤ pNorm n A := by
  have h := row_bound n A i.val i.isLt
  rw [← Fin.sum_univ_eq_sum_range] at h
  rw [pNorm, le_div_iff₀ (by positivity : (0:ℝ) < 2^n), mul_comm]
  exact h

/-- If an invertible change of basis conjugates a diagonal to A, the
Pauli norm of A is at least the modulus of every diagonal entry. -/
theorem conjugate_bound {n : ℕ} (A : Entries) (d : Fin (2^n) → ℂ)
    (U V : Square n) (hVU : V * U = 1)
    (hA : restrictTo n A = U * Matrix.diagonal d * V) (a : Fin (2^n)) :
    ‖d a‖ ≤ pNorm n A := by
  classical
  have hcol : restrictTo n A * U = U * Matrix.diagonal d := by
    rw [hA, Matrix.mul_assoc (U * Matrix.diagonal d), hVU, mul_one]
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin (2^n)))
    (fun j => ‖U j a‖) ⟨a, mem_univ _⟩
  have hpos : 0 < ‖U i a‖ := by
    by_contra! hn
    have hz : ∀ j, U j a = 0 := fun j =>
      norm_eq_zero.mp (le_antisymm (le_trans (hi j (mem_univ _)) hn) (norm_nonneg _))
    have bad := congrArg (fun M : Square n => M a a) hVU
    simp [Matrix.mul_apply, hz] at bad
  apply le_of_mul_le_mul_right _ hpos
  have eq := congrArg (fun M : Square n => M i a) hcol
  change (restrictTo n A * U) i a = (U * Matrix.diagonal d) i a at eq
  rw [Matrix.mul_diagonal, Matrix.mul_apply] at eq
  calc
    ‖d a‖ * ‖U i a‖ = ‖∑ j, restrictTo n A i j * U j a‖ := by
      rw [eq, norm_mul, mul_comm]
    _ ≤ ∑ j, ‖restrictTo n A i j * U j a‖ := norm_sum_le _ _
    _ ≤ (∑ j, ‖restrictTo n A i j‖) * ‖U i a‖ := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro j hj
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hi j hj) (norm_nonneg _)
    _ ≤ pNorm n A * ‖U i a‖ := mul_le_mul_of_nonneg_right (row_bound_fin n A i) hpos.le

/-- The explicit diagonal array for an integer-valued list. -/
def diag (v : ℕ → ℤ) : Entries := fun i j => if i = j then v i else 0

theorem restrict_diag (n : ℕ) (v : ℕ → ℤ) :
    restrictTo n (diag v) = Matrix.diagonal (fun i : Fin (2^n) => (v i.val : ℂ)) := by
  ext i j
  simp [restrictTo, diag, Matrix.diagonal_apply, Fin.val_inj]

/-- Integer recursion: the I and Z coefficient branches on a diagonal. -/
def diagMass : ℕ → (ℕ → ℤ) → ℕ
  | 0, v => (v 0).natAbs
  | n+1, v =>
    diagMass n (fun i => v (2*i) + v (2*i+1)) +
    diagMass n (fun i => v (2*i) - v (2*i+1))

theorem diagonal_reduction (n : ℕ) (v : ℕ → ℤ) :
    coeffMass n (diag v) = (diagMass n v : ℝ) := by
  induction n generalizing v with
  | zero => simp [diag, coeffMass, diagMass, Complex.norm_intCast, Int.cast_natAbs, Int.cast_abs]
  | succ n ih =>
    have h₁ : (fun i j => diag v (2*i) (2*j) + diag v (2*i+1) (2*j+1)) =
        diag (fun i => v (2*i) + v (2*i+1)) := by
      funext i j
      by_cases h : i = j
      · subst j; simp [diag]
      · simp [diag, h, show 2*i ≠ 2*j by omega, show 2*i+1 ≠ 2*j+1 by omega]
    have h₂ : (fun i j => diag v (2*i) (2*j) - diag v (2*i+1) (2*j+1)) =
        diag (fun i => v (2*i) - v (2*i+1)) := by
      funext i j
      by_cases h : i = j
      · subst j; simp [diag]
      · simp [diag, h, show 2*i ≠ 2*j by omega, show 2*i+1 ≠ 2*j+1 by omega]
    have h₃ : (fun i j => diag v (2*i) (2*j+1) + diag v (2*i+1) (2*j)) =
        (fun _ _ => (0:ℂ)) := by
      funext i j
      simp [diag, show 2*i ≠ 2*j+1 by omega, show 2*i+1 ≠ 2*j by omega]
    have h₄ : (fun i j => Complex.I * (diag v (2*i) (2*j+1) - diag v (2*i+1) (2*j))) =
        (fun _ _ => (0:ℂ)) := by
      funext i j
      simp [diag, show 2*i ≠ 2*j+1 by omega, show 2*i+1 ≠ 2*j by omega]
    rw [coeffMass, h₁, h₂, h₃, h₄, zero_mass, ih, ih, diagMass, Nat.cast_add]
    simp

private theorem mass_const (n : ℕ) (c : ℤ) :
    diagMass n (fun _ => c) = 2^n * c.natAbs := by
  induction n generalizing c with
  | zero => simp [diagMass]
  | succ n ih =>
    rw [diagMass, ih, ih, sub_self, ← two_mul, Int.natAbs_mul, pow_succ]
    simp [mul_assoc]

private theorem mass_scale (n : ℕ) (v : ℕ → ℤ) (c : ℤ) :
    diagMass n (fun i => c * v i) = c.natAbs * diagMass n v := by
  induction n generalizing v with
  | zero => simp [diagMass, Int.natAbs_mul]
  | succ n ih =>
    rw [diagMass, diagMass]
    simp only [← mul_add, ← mul_sub]
    rw [ih (fun i => v (2*i) + v (2*i+1)), ih (fun i => v (2*i) - v (2*i+1)), mul_add]

/-- Add a low bit. Choose c=1, a=0 for identity padding, or c=2,
a=±1 to keep entries distinct within each pair. -/
def step (c a : ℤ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  c * v (i / 2) + if i % 2 = 0 then a else -a

@[simp] theorem step_even (c a : ℤ) (v : ℕ → ℤ) (i : ℕ) :
    step c a v (2*i) = c * v i + a := by
  simp [step, show 2*i/2 = i by omega, show 2*i%2 = 0 by omega]

@[simp] theorem step_odd (c a : ℤ) (v : ℕ → ℤ) (i : ℕ) :
    step c a v (2*i+1) = c * v i - a := by
  simp [step, show (2*i+1)/2 = i by omega, show (2*i+1)%2 = 1 by omega, sub_eq_add_neg]

theorem step_mass (n : ℕ) (v : ℕ → ℤ) (c a : ℤ) :
    diagMass (n+1) (step c a v) =
      (2*c).natAbs * diagMass n v + 2^n * (2*a).natAbs := by
  have h₁ : (fun i => step c a v (2*i) + step c a v (2*i+1)) =
      (fun i => 2*c*v i) := by funext i; rw [step_even, step_odd]; ring
  have h₂ : (fun i => step c a v (2*i) - step c a v (2*i+1)) =
      (fun _ => 2*a) := by funext i; rw [step_even, step_odd]; ring
  rw [diagMass, h₁, h₂, mass_scale, mass_const]

theorem step_norm (n : ℕ) (v : ℕ → ℤ) (c a : ℤ) :
    pNorm (n+1) (diag (step c a v)) =
      c.natAbs * pNorm n (diag v) + a.natAbs := by
  rw [pNorm, pNorm, diagonal_reduction, diagonal_reduction, step_mass, pow_succ]
  simp only [Int.natAbs_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    show (2:ℤ).natAbs = 2 by rfl]
  field_simp
  ring

def grow (c a : ℤ) : ℕ → (ℕ → ℤ) → (ℕ → ℤ)
  | 0, v => v
  | k+1, v => step c a (grow c a k v)

/-- An explicit bijection of the diagonal entries (multiplicities included). -/
def SameSpectrum (n : ℕ) (v w : ℕ → ℤ) : Prop :=
  ∃ p : Equiv.Perm (Fin (2^n)), ∀ i, w i.val = v (p i).val

/-- A reordering is realized by a unitary permutation matrix. -/
theorem permuted_matrix {n : ℕ} {v w : ℕ → ℤ} (h : SameSpectrum n v w) :
    ∃ U : Square n, U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      restrictTo n (diag w) = U * restrictTo n (diag v) * U.conjTranspose := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.permMatrix ℂ, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_permMatrix, Equiv.Perm.inv_def]
    change p.symm.toPEquiv.toMatrix * p.toPEquiv.toMatrix = (1 : Square n)
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [PEquiv.toMatrix, Matrix.one_apply, Equiv.toPEquiv_apply, eq_comm]
  · rw [Matrix.conjTranspose_permMatrix, Equiv.Perm.inv_def]
    change p.toPEquiv.toMatrix * p.symm.toPEquiv.toMatrix = (1 : Square n)
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext i j
    simp [PEquiv.toMatrix, Matrix.one_apply, Equiv.toPEquiv_apply, eq_comm]
  · rw [Matrix.conjTranspose_permMatrix, Equiv.Perm.inv_def]
    change _ = p.toPEquiv.toMatrix * _ * p.symm.toPEquiv.toMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
      restrict_diag, restrict_diag]
    ext i j
    simp [Matrix.diagonal_apply, hp]

theorem grow_spectrum (n k : ℕ) (c a : ℤ) (v w : ℕ → ℤ) (h : SameSpectrum n v w) :
    SameSpectrum (n+k) (grow c a k v) (grow c (-a) k w) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    let E : Fin (2^(n+k)) × Fin 2 ≃ Fin (2^(n+(k+1))) := finProdFinEquiv
    let F := Equiv.prodCongr p (Equiv.swap (0:Fin 2) 1)
    refine ⟨E.symm.trans (F.trans E), ?_⟩
    intro x
    obtain ⟨⟨i,b⟩,rfl⟩ := E.surjective x
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, grow]
    change step c (-a) (grow c (-a) k w) (b.val + 2*i.val) =
      step c a (grow c a k v) (((Equiv.swap (0:Fin 2) 1) b).val + 2*(p i).val)
    fin_cases b
    · change step c (-a) (grow c (-a) k w) (0 + 2*i.val) =
        step c a (grow c a k v) (1 + 2*(p i).val)
      rw [zero_add, add_comm 1, step_even, step_odd, hp, sub_eq_add_neg]
    · change step c (-a) (grow c (-a) k w) (1 + 2*i.val) =
        step c a (grow c a k v) (0 + 2*(p i).val)
      rw [zero_add, add_comm 1, step_odd, step_even, hp, sub_neg_eq_add]

/-- Ascending order with a minimum spacing of d between unequal positions. -/
def Spaced (n : ℕ) (v : ℕ → ℤ) (d : ℤ) : Prop :=
  ∀ i j, i < j → j < 2^n → v i + d ≤ v j

theorem grow_order (n k : ℕ) (v : ℕ → ℤ) (d : ℤ) (hd : 0 ≤ d)
    (a : ℤ) (ha : d = 2*a) (c : ℤ) (hc : c = 2 ∨ (c = 1 ∧ d = 0))
    (h : Spaced n v d) : Spaced (n+k) (grow c (-a) k v) d := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i j hij hj
    rw [← Nat.add_assoc, pow_succ'] at hj
    rw [grow]
    unfold step
    have hdiv : i/2 ≤ j/2 := Nat.div_le_div_right hij.le
    rcases lt_or_eq_of_le hdiv with ht | he
    · have hb := ih (i/2) (j/2) ht (by omega)
      rcases hc with rfl | ⟨rfl, _⟩ <;> split_ifs <;> omega
    · rw [he, if_pos (show i%2 = 0 by omega), if_neg (show j%2 ≠ 0 by omega)]
      omega

def signBit (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

/-- Four one-site Z strings and their product. -/
def original (i : ℕ) : ℤ :=
  let a := signBit i
  let b := signBit (i / 2)
  let c := signBit (i / 4)
  let d := signBit (i / 8)
  a + b + c + d + a * b * c * d

def ascending (i : ℕ) : ℤ := if i < 5 then -3 else if i < 15 then 1 else 5

/-- Each position in the ascending list points to its old location. -/
def ordering : Equiv.Perm (Fin 16) where
  toFun := ![15,14,13,11,7,12,10,9,8,6,5,4,3,2,1,0]
  invFun := ![15,14,13,12,11,10,9,4,8,7,6,3,5,2,1,0]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem reordered (i : Fin 16) : ascending i.val = original (ordering i).val := by
  fin_cases i <;> rfl

/-- Separate the eigenvalues without losing the nonnegative Z expansion. -/
def simpleDiag (i : ℕ) : ℤ := 8 * original i + 15 - 2 * (i : ℤ)

def simpleAsc (i : ℕ) : ℤ :=
  ([-39,-37,-35,-31,-23,-1,3,5,7,11,13,15,17,19,21,55] : List ℤ).getD i 0

theorem simple_reordered (i : Fin 16) :
    simpleAsc i.val = simpleDiag (ordering i).val := by
  fin_cases i <;> rfl

theorem simple_increases (i : Fin 15) : simpleAsc i.val < simpleAsc (i.val + 1) := by
  fin_cases i <;> decide


private theorem perm_spectrum (v w : ℕ → ℤ)
    (h : ∀ i : Fin 16, w i.val = v (ordering i).val) : SameSpectrum 4 v w :=
  ⟨ordering, h⟩

private theorem ascending_order : Spaced 4 ascending 0 := by
  intro i j hij _
  unfold ascending
  split_ifs <;> omega

private theorem simple_order : Spaced 4 simpleAsc 2 := by
  have h : ∀ i : Fin 15, simpleAsc i.val + 2 ≤ simpleAsc (i.val+1) := by
    intro i; fin_cases i <;> decide
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have h' : simpleAsc j + 2 ≤ simpleAsc (j+1) := h ⟨j, by norm_num at hj; omega⟩
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact h'
    · have := ih hlt (by omega)
      omega

private theorem norm_base (v : ℕ → ℤ) :
    pNorm 4 (diag v) = (diagMass 4 v : ℝ) / 16 := by
  rw [pNorm, diagonal_reduction]
  norm_num

theorem identity_norm (k : ℕ) (v : ℕ → ℤ) :
    pNorm (4+k) (diag (grow 1 0 k v)) = pNorm 4 (diag v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, grow, step_norm, ih]
    simp

theorem separated_norm (k : ℕ) (v : ℕ → ℤ) (a : ℤ) (ha : a.natAbs = 1) :
    pNorm (4+k) (diag (grow 2 a k v)) = (pNorm 4 (diag v) + 1) * 2^k - 1 := by
  induction k with
  | zero => simp [grow]
  | succ k ih =>
    rw [← Nat.add_assoc, grow, step_norm, ih, ha, pow_succ]
    norm_num
    ring

def Minimizes (n : ℕ) (v : ℕ → ℤ) : Prop :=
  ∀ (A : Entries) (U V : Square n), V * U = 1 →
    restrictTo n A = U * restrictTo n (diag v) * V →
    pNorm n (diag v) ≤ pNorm n A

theorem attained (n : ℕ) (v : ℕ → ℤ) (h : pNorm n (diag v) = (v 0 : ℝ)) :
    Minimizes n v := by
  intro A U V hVU hA
  rw [restrict_diag] at hA
  have he := conjugate_bound A _ U V hVU hA ⟨0, by positivity⟩
  change ‖(v 0 : ℂ)‖ ≤ pNorm n A at he
  rw [Complex.norm_intCast] at he
  rw [h]
  exact (le_abs_self _).trans he

theorem sorting_counterexample (k : ℕ) :
    ∃ v w, SameSpectrum (4+k) v w ∧ Spaced (4+k) w 0 ∧
      pNorm (4+k) (diag v) = 5 ∧ pNorm (4+k) (diag w) = 6 ∧ Minimizes (4+k) v := by
  have hv : pNorm (4+k) (diag (grow 1 0 k original)) = 5 := by
    rw [identity_norm, norm_base, show diagMass 4 original = 80 by decide]; norm_num
  have hw : pNorm (4+k) (diag (grow 1 0 k ascending)) = 6 := by
    rw [identity_norm, norm_base, show diagMass 4 ascending = 96 by decide]; norm_num
  have hz : grow 1 0 k original 0 = 5 := by
    clear hv hw
    induction k with
    | zero => rfl
    | succ k ih => simp [grow, step, ih]
  refine ⟨grow 1 0 k original, grow 1 0 k ascending, ?_, ?_, hv, hw, ?_⟩
  · simpa only [neg_zero] using grow_spectrum 4 k 1 0 original ascending
      (perm_spectrum original ascending reordered)
  · simpa only [neg_zero] using grow_order 4 k ascending 0 le_rfl 0 (by decide) 1
      (by decide) ascending_order
  · apply attained; rw [hv, hz]; norm_num

theorem simple_counterexample (k : ℕ) :
    ∃ v w, SameSpectrum (4+k) v w ∧ Spaced (4+k) w 2 ∧
      pNorm (4+k) (diag v) = 56 * 2^k - 1 ∧
      pNorm (4+k) (diag w) = (127/2) * 2^k - 1 ∧ Minimizes (4+k) v := by
  have hv : pNorm (4+k) (diag (grow 2 1 k simpleDiag)) = 56 * 2^k - 1 := by
    rw [separated_norm k simpleDiag 1 rfl, norm_base,
      show diagMass 4 simpleDiag = 880 by decide]
    norm_num
  have hw : pNorm (4+k) (diag (grow 2 (-1) k simpleAsc)) = (127/2) * 2^k - 1 := by
    rw [separated_norm k simpleAsc (-1) rfl, norm_base,
      show diagMass 4 simpleAsc = 1000 by decide]
    norm_num
  have hz : grow 2 1 k simpleDiag 0 = 56 * 2^k - 1 := by
    clear hv hw
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [grow, step, Nat.zero_div, Nat.zero_mod, if_true, ih, pow_succ]
      ring
  refine ⟨grow 2 1 k simpleDiag, grow 2 (-1) k simpleAsc,
    grow_spectrum 4 k 2 1 simpleDiag simpleAsc (perm_spectrum simpleDiag simpleAsc simple_reordered),
    grow_order 4 k simpleAsc 2 (by decide) 1 (by decide) 2 (by decide) simple_order,
    hv, hw, ?_⟩
  apply attained
  rw [hv, hz]
  push_cast
  ring

/-- The sorted diagonal is a unitary conjugate with strictly larger norm,
even when all entries are separated by at least two. -/
theorem sorted_unitary_gap (k : ℕ) :
    ∃ (v w : ℕ → ℤ) (U : Square (4+k)), Spaced (4+k) w 2 ∧
      U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
      restrictTo (4+k) (diag w) =
        U * restrictTo (4+k) (diag v) * U.conjTranspose ∧
      Minimizes (4+k) v ∧
      pNorm (4+k) (diag v) < pNorm (4+k) (diag w) := by
  obtain ⟨v,w,hp,hs,hv,hw,hm⟩ := simple_counterexample k
  obtain ⟨U,hU,hU',h⟩ := permuted_matrix hp
  refine ⟨v,w,U,hs,hU,hU',h,hm,?_⟩
  rw [hv, hw]
  have hpos : (0:ℝ) < 2^k := by positivity
  linarith

end
end PauliNorm

