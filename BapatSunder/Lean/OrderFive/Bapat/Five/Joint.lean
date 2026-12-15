import Bapat.Five.Atlas
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000

theorem joint (f : Nat → Bool) (a n m : Nat) (h : every f a n)
    (k : every f (a+n) m) : every f a (n+m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Nat.add_succ,every,Bool.and_eq_true]
    rw [every,Bool.and_eq_true] at k
    refine ⟨ih k.1, ?_⟩
    rw [←Nat.add_assoc]
    exact k.2

end Bapat.Five.Registry
