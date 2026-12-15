import Bapat.Five.Program
import Bapat.Five.Assemble

namespace Bapat.Five.Tape

theorem linkRow {p : Pixel} {L K : Strip} {a b : Score}
    (h : (scores (pairProd orb p) K).eq a)
    (g : scores (fun q => scores (pairProd orb q) K) L = b) :
    scores (fun q => scores (pairProd orb q) K) (p::L) = a.plus b := by
  rw [scores,scoreEq h,g]
end Bapat.Five.Tape
