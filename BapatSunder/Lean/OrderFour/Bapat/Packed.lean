import Mathlib

/-! Exact signed vector arithmetic packed into natural numbers.
A limb has 264 bits and a fixed half-range offset. Matrix products use
native kernel operations on Nat only; no executable code is trusted. -/

open Finset BigOperators

namespace Bapat.Packed


def B : Nat := 2^264
def h : Nat := 2^263
def D (n : Nat) := ((B^n-1)/(B-1))*h
def limb (x i : Nat) := (x >>> (264*i)) % B
def decode (x i : Nat) : Int := (limb x i : Int) - h

def imix (x : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, y :: ys => limb x i * y + imix x (i+1) ys

def lsum (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => lsum x i + limb x i

def pdmul (n x : Nat) (F : List Nat) :=
  imix x 0 F + D n * (n*h+1) - (D n * lsum x n + h*F.sum)

def absol (x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => absol x i + ((limb x i-h) + (h-limb x i))
def good (n i s : Nat) := decide (2^158 + absol s n + 2*h < 2 * limb s i)
def check (n : Nat) (F T : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs => good n i (pdmul n (pdmul n x F) T) && check n F T (i+1) xs

theorem hpos : 0 < h := by decide +kernel
theorem bge : 1 < B := by decide +kernel
theorem beq : B = 2*h := by decide +kernel

theorem limb_eq (x i : ℕ) : limb x i = x / B^i % B := by
  rw [limb, Nat.shiftRight_eq_div_pow, pow_mul, B]

def encode {n : ℕ} (v : Fin n → ℕ) := ∑ i, v i * B ^ (i : ℕ)

theorem encode_zero (v : Fin 0 → ℕ) : encode v = 0 := by simp [encode]

theorem encode_succ {n : ℕ} (v : Fin (n+1) → ℕ) :
    encode v = v 0 + B * encode (fun i : Fin n => v i.succ) := by
  rw [encode, Fin.sum_univ_succ, encode, Finset.mul_sum]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
  apply congrArg
  apply sum_congr rfl
  intro i _
  ring

theorem limb_encode {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, v i < B) (i : Fin n) :
    limb (encode v) i = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [encode_succ, limb_eq]
    induction i using Fin.cases with
    | zero => simp [Nat.mod_eq_of_lt (hv 0)]
    | succ i =>
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by exact lt_trans Nat.zero_lt_one bge),
        Nat.div_eq_of_lt (hv 0), zero_add, ← limb_eq]
      exact ih _ (fun j => hv j.succ) i

theorem encode_limb {n : ℕ} (x : ℕ) (hx : x < B^n) :
    encode (fun i : Fin n => limb x i) = x := by
  induction n generalizing x with
  | zero =>
    simp at hx
    simp [encode_zero, hx]
  | succ n ih =>
    have hb : 0 < B := lt_trans Nat.zero_lt_one bge
    have hd : x / B < B^n := by rw [Nat.div_lt_iff_lt_mul hb, ← pow_succ]; exact hx
    rw [encode_succ]
    have hh : (fun i : Fin n => limb x i.succ) = (fun i : Fin n => limb (x/B) i) := by
      funext i
      simp [limb_eq, Nat.div_div_eq_div_mul, pow_succ']
    rw [hh, ih _ hd]
    simpa only [limb_eq, Fin.val_zero, pow_zero, Nat.div_one] using Nat.mod_add_div x B


theorem D_eq (n : ℕ) : D n = encode (fun _ : Fin n => h) := by
  rw [D, ← geom_sum_mul_of_one_le (bge.le), Nat.mul_div_cancel _ (Nat.sub_pos_of_lt bge),
    encode, mul_comm, mul_sum]
  exact (Fin.sum_univ_eq_sum_range (fun j => h * B^j) n).symm

def raw (x : List Nat) (i : ℕ) : ℕ := x.getD i 0

theorem imix_eq_aux (x i : ℕ) (F : List Nat) :
    imix x i F = ∑ j : Fin F.length, limb x (i+j.val) * raw F j.val := by
  induction F generalizing i with
  | nil => simp [imix]
  | cons y ys ih =>
    rw [imix, List.length_cons, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, raw, List.getD_cons_zero,
      List.getD_cons_succ]
    apply congrArg
    apply sum_congr rfl
    intro j _
    rw [Nat.add_right_comm i 1 j.val, Nat.add_assoc]

theorem imix_eq (x : ℕ) (F : List Nat) {n : ℕ} (hn : F.length = n) :
    imix x 0 F = ∑ j : Fin n, limb x j.val * raw F j.val := by
  subst n
  simpa using imix_eq_aux x 0 F

theorem lsum_eq (x n : ℕ) :
    lsum x n = ∑ i : Fin n, limb x i := by
  simp only [Fin.sum_univ_eq_sum_range (limb x)]
  induction n with
  | zero => simp [lsum]
  | succ n ih => rw [lsum, sum_range_succ, ih]

theorem list_sum_eq (F : List Nat) {n : ℕ} (hn : F.length = n) :
    F.sum = ∑ j : Fin n, raw F j.val := by
  subst n
  induction F with
  | nil => simp
  | cons y ys ih =>
    rw [List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    simp [raw]

theorem absol_eq (x n : ℕ) :
    (absol x n : ℤ) = ∑ i : Fin n, |decode x i| := by
  rw [Fin.sum_univ_eq_sum_range (fun j => |decode x j|)]
  induction n with
  | zero => simp [absol]
  | succ n ih =>
    rw [absol, sum_range_succ, Nat.cast_add, ih]
    apply congrArg
    unfold decode
    rcases le_total (limb x n) h with hh | hh
    · rw [abs_of_nonpos (by omega : (limb x n : ℤ) - h ≤ 0)]
      omega
    · rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (limb x n : ℤ) - h)]
      omega


theorem centered_expansion {n : ℕ} (x : ℕ) (hx : x < B^n) :
    (x : ℤ) - D n = ∑ j : Fin n, decode x j * (B:ℤ)^j.val := by
  have e := congrArg (Nat.cast : ℕ → ℤ) (encode_limb x hx)
  rw [← e, D_eq]
  simp only [encode, decode, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, sub_mul, sum_sub_distrib]

theorem pdmul_eq {n : ℕ} (F : List Nat) (hn : F.length = n) (x : ℕ) :
    pdmul n x F = ((D n : ℤ) + ∑ j : Fin n, decode x j * ((raw F j : ℤ) - D n)).toNat := by
  have e : (imix x 0 F : ℤ) + (D n : ℤ) * ((n:ℤ)*h+1) -
          ((D n : ℤ) * lsum x n + (h:ℤ)*F.sum) =
      (D n : ℤ) + ∑ j : Fin n, decode x j * ((raw F j : ℤ) - D n) := by
    rw [imix_eq _ _ hn, lsum_eq, list_sum_eq _ hn]
    simp only [decode, sub_mul, mul_sub, Nat.cast_sum, Nat.cast_mul, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← e]
  unfold pdmul
  rw [← Int.toNat_sub]
  push_cast
  rfl


theorem decode_pdmul {n : ℕ} (F : List Nat) (hn : F.length = n)
    (hf : ∀ j : Fin n, raw F j < B^n) (x : ℕ) (v : Fin n → ℤ)
    (hv : ∀ i, v i = ∑ j : Fin n, decode x j * decode (raw F j) i)
    (hb : ∀ i, |v i| < h) (i : Fin n) :
    decode (pdmul n x F) i = v i := by
  let u : Fin n → ℕ := fun i => (v i + (h:ℤ)).toNat
  have hu (j : Fin n) : (u j : ℤ) = v j + h := by
    apply Int.toNat_of_nonneg
    have := (abs_lt.mp (hb j)).1
    omega
  have ub (j : Fin n) : u j < B := by
    have := (abs_lt.mp (hb j)).2
    have := hu j
    rw [beq]
    omega
  have ec : (D n : ℤ) + ∑ j : Fin n, decode x j * ((raw F j : ℤ) - D n) =
      (encode u : ℤ) := by
    simp_rw [centered_expansion _ (hf _), mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, ← hv]
    rw [D_eq]
    simp only [encode, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hu, add_mul, sum_add_distrib,
      add_comm]
  rw [pdmul_eq _ hn, ec, Int.toNat_natCast, decode, limb_encode u ub, hu]
  ring


def allFrom (test : ℕ → ℕ → Bool) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, x :: xs => test i x && allFrom test (i+1) xs

def checkRows (n b : ℕ) (F T : List ℕ) :=
  allFrom (fun i x => decide (x < B^n) &&
    allFrom (fun j y => decide (limb x j = limb y i) &&
      decide (limb x j ≤ h+b) && decide (h ≤ limb x j + b)) 0 T) 0 F

def accepted (n : ℕ) (F W T : List ℕ) :=
  decide (n ≤ 200) && decide (F.length = n) && decide (W.length = n) &&
    decide (T.length = n) && checkRows n (2^153) F F && checkRows n (2^44) T W &&
    check n F T 0 W

theorem allFrom_ok (f : ℕ → ℕ → Bool) (a : ℕ) (l : List ℕ) (hl : allFrom f a l = true)
    (j : ℕ) (hj : j < l.length) : f (a+j) (raw l j) = true := by
  induction l generalizing a j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [allFrom, Bool.and_eq_true] at hl
    cases j with
    | zero => simpa [raw] using hl.1
    | succ j =>
      rw [← Nat.add_assoc, Nat.add_right_comm]
      simpa [raw] using ih (a+1) hl.2 j (by simpa using hj)

theorem check_ok (n : ℕ) (F T : List ℕ) (a : ℕ) (W : List ℕ)
    (hw : check n F T a W = true) (j : ℕ) (hj : j < W.length) :
    good n (a+j) (pdmul n (pdmul n (raw W j) F) T) = true := by
  induction W generalizing a j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [check, Bool.and_eq_true] at hw
    cases j with
    | zero => simpa [raw] using hw.1
    | succ j =>
      rw [← Nat.add_assoc, Nat.add_right_comm]
      simpa [raw] using ih (a+1) hw.2 j (by simpa using hj)


def unmat (n : ℕ) (F : List ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => decode (raw F i) j

open Matrix

theorem rows_ok {n b : ℕ} {F T : List ℕ} (hf : F.length = n) (ht : T.length = n)
    (ck : checkRows n b F T = true) :
    (∀ i : Fin n, raw F i < B^n) ∧ unmat n F = (unmat n T)ᵀ ∧
      (∀ i j, |unmat n F i j| ≤ (b:ℤ)) := by
  have hr (i : Fin n) := allFrom_ok _ _ _ ck i.val (by simp [hf])
  simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hr
  have hs (i j : Fin n) :=
    allFrom_ok _ _ _ (hr i).2 j.val (by simp [ht])
  simp only [Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hs
  refine ⟨fun i => (hr i).1, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, unmat, Matrix.of_apply, decode, (hs i j).1.1]
  · intro i j
    have := hs i j
    simp only [unmat, Matrix.of_apply, decode, abs_le]
    omega

theorem dot_bound {n : ℕ} (hn : n ≤ 200) (v w : Fin n → ℤ) {b c : ℤ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hv : ∀ i, |v i| ≤ b) (hw : ∀ i, |w i| ≤ c) :
    |∑ i, v i * w i| ≤ 200*b*c := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, b*c := sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (hv i) (hw i) (abs_nonneg _) hb
    _ = (n:ℤ) * (b*c) := by simp [nsmul_eq_mul]
    _ ≤ 200 * (b*c) := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (mul_nonneg hb hc)
    _ = _ := by ring

theorem decode_row {n : ℕ} {F W T : List ℕ} (hn : n ≤ 200)
    (hf : F.length = n) (hw : W.length = n) (ht : T.length = n)
    (cf : checkRows n (2^153) F F = true) (ct : checkRows n (2^44) T W = true)
    (i j : Fin n) :
    decode (pdmul n (pdmul n (raw W i) F) T) j =
      (unmat n W * unmat n F * (unmat n W)ᵀ) i j := by
  obtain ⟨hf0,_,hf1⟩ := rows_ok hf hf cf
  obtain ⟨ht0,he,ht1⟩ := rows_ok ht hw ct
  have hW (a b : Fin n) : |unmat n W a b| ≤ (2:ℤ)^44 := by
    have := ht1 b a
    rw [he, Matrix.transpose_apply] at this
    exact_mod_cast this
  have hF (a b : Fin n) : |unmat n F a b| ≤ (2:ℤ)^153 := by
    exact_mod_cast hf1 a b
  have hz (b : Fin n) : |(unmat n W * unmat n F) i b| ≤ 200*(2:ℤ)^44*2^153 := by
    rw [Matrix.mul_apply]
    exact dot_bound hn _ _ (by norm_num) (by norm_num) (hW i) (fun a => hF a b)
  have hz' (b : Fin n) :
      decode (pdmul n (raw W i) F) b = (unmat n W * unmat n F) i b :=
    decode_pdmul F hf hf0 _ (fun a => (unmat n W * unmat n F) i a)
      (fun a => by dsimp only; rw [Matrix.mul_apply]; rfl)
      (fun a => (hz a).trans_lt (by decide +kernel)) b
  apply decode_pdmul T ht ht0 _ (fun a => (unmat n W * unmat n F * (unmat n W)ᵀ) i a) _ _ j
  · intro b
    dsimp only
    rw [Matrix.mul_apply, ← he]
    simp_rw [hz']
    rfl
  · intro b
    dsimp only
    rw [Matrix.mul_apply]
    refine (dot_bound hn _ _ (by norm_num : (0:ℤ) ≤ 200*2^44*2^153)
      (by norm_num : (0:ℤ) ≤ 2^44) hz (fun a => hW b a)).trans_lt ?_
    decide +kernel


structure Dominates {n : ℕ} (F W : Matrix (Fin n) (Fin n) ℤ) : Prop where
  size : n ≤ 200
  symm : F = Fᵀ
  small : ∀ i j, |W i j| ≤ 2^44
  margin : ∀ i, (2:ℤ)^158 + ∑ j, |(W * F * Wᵀ) i j| < 2 * (W * F * Wᵀ) i i

theorem accepted_sound {n : ℕ} {F W T : List ℕ} (ha : accepted n F W T = true) :
    Dominates (unmat n F) (unmat n W) := by
  simp only [accepted, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨hn,hf⟩,hw⟩,ht⟩,cf⟩,ct⟩,ck⟩ := ha
  obtain ⟨_,he,_⟩ := rows_ok hf hf cf
  obtain ⟨_,htw,ht1⟩ := rows_ok ht hw ct
  refine ⟨hn, he, ?_, ?_⟩
  · intro i j
    have := ht1 j i
    rw [htw, Matrix.transpose_apply] at this
    exact_mod_cast this
  · intro i
    have h0 := check_ok _ _ _ 0 _ ck i (by simp [hw])
    rw [Nat.zero_add, good, decide_eq_true_eq] at h0
    let x := pdmul n (pdmul n (raw W i) F) T
    have h1 : (2:ℤ)^158 + (absol x n : ℤ) + 2 * h < 2 * (limb x i : ℤ) := by
      exact_mod_cast h0
    simp_rw [← decode_row hn hf hw ht cf ct, ← absol_eq]
    unfold decode
    dsimp [x] at h1
    omega

end Bapat.Packed
