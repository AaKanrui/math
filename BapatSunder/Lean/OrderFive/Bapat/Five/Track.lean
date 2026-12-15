import Bapat.Five.Byte
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Signed Kronecker evaluation with an explicit cost budget. The
coefficient bound is the proof that this evaluation has no collisions. -/
open Finset BigOperators
namespace Bapat.Five.Tape
noncomputable section

def packed (n : ℕ) (c : ℕ → ℤ) : ℤ := ∑ i ∈ range n, c i * (margin:ℤ)^i

theorem packed_succ (n : ℕ) (c : ℕ → ℤ) : packed (n+1) c =
    c 0 + (margin:ℤ) * packed n (fun i => c (i+1)) := by
  rw [packed,Finset.sum_range_succ',packed,mul_sum,pow_zero,mul_one,add_comm]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ac_rfl

theorem packed_zero {n : ℕ} {c : ℕ → ℤ} (h : packed n c = 0)
    (hb : ∀ i < n, |c i| < (margin:ℤ)) : ∀ i < n, c i = 0 := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [packed_succ] at h
    have hd : (margin:ℤ) ∣ c 0 :=
      ⟨-packed n (fun i => c (i+1)),by rw [mul_neg];exact eq_neg_of_add_eq_zero_left h⟩
    have he : c 0 = 0 := by
      by_contra hn
      exact (not_le.mpr (hb 0 (by omega))) (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hd))
    rw [he,zero_add] at h
    have hp : (margin:ℤ) ≠ 0 := by decide +kernel
    have h2 := (mul_eq_zero.mp h).resolve_left hp
    intro i hi
    cases i with
    | zero => exact he
    | succ i => exact ih h2 (fun j hj => hb (j+1) (by omega)) i (by omega)

def Tracks (n : ℕ) (f : ℕ → ℝ) (s : Score) (x : ℝ) : Prop :=
  s.cost < margin → ∃ c : ℕ → ℤ, (∀ i < n, |c i| ≤ (s.cost:ℤ)) ∧
    packed n c = s.raw ∧ (∑ i ∈ range n, (c i:ℝ) * f i) = x

namespace Tracks
variable {n : ℕ} {f : ℕ → ℝ} {s t : Score} {x y : ℝ}

theorem conclude (h : Tracks n f s x) (hc : s.closed) : x = 0 := by
  simp only [Score.closed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨c,b,u,v⟩ := h hc.1
  have z := packed_zero (u.trans hc.2) (fun i hi => lt_of_le_of_lt (b i hi)
    (Int.ofNat_lt.mpr hc.1))
  exact v.symm.trans (sum_eq_zero fun i hi => by rw [z i (mem_range.mp hi)];simp)

theorem zero : Tracks n f Score.zero 0 := by
  exact fun _ => ⟨fun _=>0,by simp [packed,Score.zero]⟩

theorem bad : Tracks n f Score.bad x := by
  intro h
  exact (lt_irrefl margin h).elim

theorem plus (h : Tracks n f s x) (k : Tracks n f t y) :
    Tracks n f (s.plus t) (x+y) := by
  intro hst
  change s.cost + t.cost < margin at hst
  obtain ⟨a,b,u,v⟩ := h (by omega)
  obtain ⟨c,d,w,z⟩ := k (by omega)
  refine ⟨fun i => a i+c i, fun i hi => ?_, ?_, ?_⟩
  · rw [Score.plus];simp only [Int.natCast_add]
    exact (abs_add_le _ _).trans (add_le_add (b i hi) (d i hi))
  · simp [packed,Score.plus,← u, ← w,add_mul, sum_add_distrib]
  · simp [←v,←z, add_mul, sum_add_distrib]

theorem mul (a : ℤ) (h : Tracks n f s x) :
    Tracks n f (Score.mul a s) ((a:ℝ)*x) := by
  intro hs
  change (a.natAbs+1)*s.cost < margin at hs
  have hcost : s.cost < margin :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hs
  obtain ⟨c,b,u,v⟩ := h hcost
  refine ⟨fun i => a*c i, fun i hi => ?_, ?_, ?_⟩
  · rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left (b i hi) (abs_nonneg a)).trans
    simp only [Score.mul,Int.natCast_mul,Int.natCast_add,Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  · simp [packed,Score.mul,←u,mul_assoc,mul_sum]
  · simp [←v,mul_assoc,mul_sum]

theorem minus (h : Tracks n f s x) (k : Tracks n f t y) :
    Tracks n f (s.minus t) (x-y) := by
  simpa [Score.minus,sub_eq_add_neg] using h.plus (k.mul (-1))

theorem point (i : ℕ) (hi : i < n) :
    Tracks n f ⟨1,(1 <<< (chunk*i) : Nat)⟩ (f i) := by
  intro _
  refine ⟨fun j => if j=i then 1 else 0, fun j _ => ?_, ?_, ?_⟩
  · simp only; split <;>simp
  · simp [packed,margin,ite_mul,hi,Nat.shiftLeft_eq,pow_mul]
  · simp [ite_mul,hi]

theorem sweep_track (k : ℕ) (p : ℕ → Score) (q : ℕ → ℝ)
    (h : ∀ i < k, Tracks n f (p i) (q i)) :
    Tracks n f (sweep 0 p k) (∑ i ∈ range k, q i) := by
  induction k with
  | zero => simpa [sweep] using (zero (f:=f) (n:=n))
  | succ k ih =>
    rw [sweep,Nat.zero_add,sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).plus (h _ (by omega))

theorem list {α : Type} (L : List α) (p : α → Score) (q : α → ℝ)
    (h : ∀ i ∈ L, Tracks n f (p i) (q i)) :
    Tracks n f (scores p L) (L.map q).sum := by
  induction L with
  | nil => simpa [scores] using (zero (f:=f) (n:=n))
  | cons a L ih =>
    rw [scores,List.map_cons,List.sum_cons]
    exact (h _ (by simp)).plus (ih (fun i hi => h i (by simp [hi])))

end Tracks
end
end Bapat.Five.Tape
