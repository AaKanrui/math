import Bapat.Five.Frame
namespace Bapat.Five.Tape

theorem scoreEq {x y : Score} (h : x.eq y = true) : x = y := by
  cases x; cases y
  simp [Score.eq] at h
  rcases h with ⟨rfl,rfl⟩
  rfl

theorem grindRow {n : Nat} {f : Nat → Score} {p q : Score} 
    (h : sweep 0 f n = p) (k : (f n).eq q) : sweep 0 f (n+1) = p.plus q := by
  rw [sweep,h,Nat.zero_add,scoreEq k]
end Bapat.Five.Tape
