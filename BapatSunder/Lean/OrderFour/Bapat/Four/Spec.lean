import Bapat.Four.Program

/-! Explicit 8-scaled formula for each matrix entry. -/
namespace Bapat.Four.Tape
open Registry

def trip (i j k : Nat) := i + 16*j + 256*k

def orient (w i j k : Nat) (c : Int) : Pixel :=
  if i ≤ j then
    if j ≤ k then ⟨w,trip i j k,c⟩
    else if i ≤ k then ⟨w,trip i k j,-c⟩ else ⟨w,trip k i j,c⟩
  else
    if i ≤ k then ⟨w,trip j i k,-c⟩
    else if j ≤ k then ⟨w,trip j k i,c⟩ else ⟨w,trip k j i,-c⟩

def diag (a b c : Nat) : Strip :=
  [⟨0,0,24⟩,⟨fromEdge a b,0,8⟩,⟨fromEdge a c,0,8⟩,⟨fromEdge b c,0,8⟩]

def plain (x y a b : Nat) : Strip :=
  [⟨0,0,12⟩,⟨fromEdge x y,0,12⟩,⟨fromEdge a b,0,4⟩,⟨fromEdge x y + fromEdge a b,0,4⟩,
   ⟨fromEdge x a,0,4⟩,⟨fromEdge y a,0,4⟩,⟨fromEdge x b,0,4⟩,⟨fromEdge y b,0,4⟩]

def twist (x y a b : Nat) : Strip :=
  [orient 0 x y a 4, orient 0 x y b 4]

structure Address where
  self : Bool
  key : Nat

def Address.v (u : Address) := vertex (u.key%24)
def Address.atV (u : Address) (i : Nat) := arg4 u.v i

def Address.real (u : Address) : Strip :=
  if u.self then diag (u.atV 1) (u.atV 2) (u.atV 3)
  else plain (u.atV 0) (u.atV 1) (u.atV 2) (u.atV 3)
def Address.imag (u : Address) : Strip :=
  if u.self then [] else twist (u.atV 0) (u.atV 1) (u.atV 2) (u.atV 3)

def left (i : Nat) : Address :=
  match i with
  | 0 => ⟨true,0⟩
  | 1 => ⟨false,0⟩
  | 2 => ⟨false,2⟩
  | _ => ⟨false,4⟩

def right (i : Nat) : Address :=
  match i with
  | 0 => ⟨false,0⟩
  | 1 => ⟨true,6⟩
  | 2 => ⟨false,14⟩
  | _ => ⟨false,20⟩

def qPaint (q : Mapper) := sweep 0 (fun i => paint q (left i).real) 4

def diagonalPaint (q : Mapper) (i : Nat) :=
  (blend q (left i).real (left i).real).plus (blend q (left i).imag (left i).imag)

def realPaint (q : Mapper) (i : Nat) :=
  (blend q (left i).real (right i).real).minus (blend q (left i).imag (right i).imag)

def imagPaint (q : Mapper) (i : Nat) :=
  (blend q (left i).real (right i).imag).plus (blend q (left i).imag (right i).real)

end Bapat.Four.Tape
