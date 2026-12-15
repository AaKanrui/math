import Bapat.Four.Frame
namespace Bapat.Four.Tape
open Registry

def box (g n : Nat) := decide (g < 16^6) && every (fun i=> decide (digit g i ≤ n)) 0 6

def stone (a : Nat) :=
  (box (tableKey a) 2 && decide (x0 a < 4)) && decide (y0 a < 4)

structure Act where
  m : Nat
  key : Nat → Nat
  mul : Nat → Nat → Nat
  div : Nat → Nat → Nat

def Act.lbl (H : Act) (i : Nat) := vertex (H.key i % 24)
def Act.edg (H : Act) (i : Nat) := substitute (H.key i % 24)

def Act.image (H : Act) (i j : Nat) := digit (H.lbl i) j % 4

def Act.checked (H : Act) :=
  decide (0 < H.m) &&
  every (fun i=> every (fun j =>
    let k := H.mul i j
    (decide (k < H.m) && (H.div i k == j)) && every (fun p =>
      H.image k p == H.image i (H.image j p)) 0 4) 0 H.m) 0 H.m

def Act.valid (H : Act) (X : Frame) :=
  (X.m == H.m) && every (fun i => stone (X.rep i) && every (fun j =>
    let a := X.rep i
    let u := X.turn i j
    ((tableKey u == rotate (H.edg j) (tableKey a)) &&
      (X.t == 0 || x0 u == H.image j (x0 a))) &&
      (X.t == 0 || X.t == 1 || y0 u == H.image j (y0 a))) 0 H.m) 0 X.n

end Bapat.Four.Tape
