import Bapat.FastPacked
import Bapat.Dominance

/-! A verified congruence transfers positivity from a strictly positive
definite matrix to a potentially singular projection of it. -/
open Matrix
open Bapat.Packed
namespace Bapat.Four.Congruence

def productOK (n : ℕ) (H P T C : List ℕ) : Bool :=
  decide (P.length = n) && decide (T.length = n) &&
    fastRows n (2^44) P 0 T &&
    allFrom (fun i x => pdmul n (pdmul n x H) T == raw C i) 0 P

theorem gram_pos {n : ℕ} {H W V P T C : List ℕ}
    (hs : fastAccepted n H W V = true) (hp : productOK n H P T C = true) :
    (realMat (unmat n C)).PosSemidef := by
  have hpos := (fast_sound hs).base_posDef
  unfold fastAccepted at hs
  rw [rows_eq,rows_eq] at hs
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hn,hh⟩,_⟩,_⟩,cf⟩,_⟩,_⟩ := hs
  unfold productOK at hp
  rw [rows_eq] at hp
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨sp,st⟩,ht⟩,he⟩ := hp
  have hm : unmat n C = unmat n P * unmat n H * (unmat n P)ᵀ := by
    ext i j
    rw [← decode_row hn hh sp st cf ht i j]
    have h := allFrom_ok _ 0 P he i.val (by simp [sp])
    simp only [Nat.zero_add, beq_iff_eq] at h
    rw [h]
    rfl
  have hu : realMat (unmat n C) =
      realMat (unmat n P) * realMat (unmat n H) * (realMat (unmat n P))ᴴ := by
    rw [hm]
    ext i j
    simp [realMat, Matrix.mul_apply]
  rw [hu]
  exact hpos.posSemidef.mul_mul_conjTranspose_same _
end Bapat.Four.Congruence

#print axioms Bapat.Four.Congruence.gram_pos
