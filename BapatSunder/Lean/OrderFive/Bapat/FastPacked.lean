import Bapat.Packed

namespace Bapat.Packed


def same (b i x : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | j, y :: ys =>
    (limb x j == limb y i) && Nat.ble (limb x j) (h+b) && Nat.ble h (limb x j + b)
      && same b i x (j+1) ys

def fastRows (n b : Nat) (T : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs =>
    Nat.ble (x+1) (B^n) && same b i x 0 T && fastRows n b T (i+1) xs

def fastAccepted (n : Nat) (F W T : List Nat) :=
  decide (n ≤ 200) && decide (F.length = n) && decide (W.length = n) &&
    decide (T.length = n) && fastRows n (2^153) F 0 F && fastRows n (2^44) W 0 T &&
    check n F T 0 W

theorem same_eq (b i x j : ℕ) (T : List ℕ) :
    same b i x j T = allFrom (fun k y => decide (limb x k = limb y i) &&
      decide (limb x k ≤ h+b) && decide (h ≤ limb x k+b)) j T := by
  induction T generalizing j with
  | nil => rfl
  | cons y ys ih =>
    rw [same, allFrom, ih]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, decide_eq_true_eq]

theorem rows_eq (n b : ℕ) (T : List ℕ) (i : ℕ) (F : List ℕ) :
    fastRows n b T i F = allFrom (fun k x => decide (x < B^n) &&
      allFrom (fun j y => decide (limb x j = limb y k) &&
        decide (limb x j ≤ h+b) && decide (h ≤ limb x j+b)) 0 T) i F := by
  induction F generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [fastRows, allFrom, ih, same_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Nat.succ_le_iff]

theorem fast_sound {n : ℕ} {F W T : List ℕ} (hc : fastAccepted n F W T = true) :
    Dominates (unmat n F) (unmat n W) := by
  apply accepted_sound (T := T)
  unfold fastAccepted at hc
  rw [rows_eq, rows_eq] at hc
  exact hc

end Bapat.Packed
