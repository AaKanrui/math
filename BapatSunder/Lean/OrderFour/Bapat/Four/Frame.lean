import Bapat.Four.Atlas

/-! Bytecode for the three Gram terms. Only strict lower-triangular
coefficients need to be doubled, by symmetry after orbit averaging. -/
namespace Bapat.Four.Tape
open Registry

def x0 (u : Nat) := (u >>> 40) % 16
def y0 (u : Nat) := (u >>> 44) % 16

def term (t a b : Nat) : Score :=
  let c := tableKey a + tableKey b
  if t == 0 then point atlas c
  else if t == 1 then point atlas (c + fromEdge (x0 a) (x0 b))
  else
    let d := c + fromEdge (x0 a) (x0 b) + fromEdge (y0 a) (y0 b)
    let e := c + fromEdge (x0 a) (y0 b) + fromEdge (y0 a) (x0 b)
    let f := c + fromEdge (x0 a) (y0 a) + fromEdge (x0 b) (y0 b)
    (Score.mul 3 ((point atlas d).plus (point atlas e))).minus (Score.mul 2 (point atlas f))

structure Frame where
  t : Nat
  n : Nat
  m : Nat
  rep : Nat → Nat
  turn : Nat → Nat → Nat
  mat : List Nat

def Frame.coeff (X : Frame) (i j : Nat) : Int :=
  let row := X.mat.getD i 0
  let limb : Nat := (row >>> (264*j)) % 2^264
  (limb:Int) - (2^263:Nat)

def Frame.entry (X : Frame) (i j : Nat) := Score.mul
  (if i == j then X.coeff i j else 2 * X.coeff i j)
  (sweep 0 (fun k => term X.t (X.rep i) (X.turn j k)) X.m)

def Frame.row (X : Frame) (i : Nat) := sweep 0 (X.entry i) (i+1)

def Frame.total (X : Frame) := sweep 0 X.row X.n

end Bapat.Four.Tape
