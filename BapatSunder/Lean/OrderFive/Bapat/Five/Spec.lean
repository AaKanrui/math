import Bapat.Five.Program

/-! Explicit 16-scaled formula for each matrix entry. -/
namespace Bapat.Five.Tape
open Registry

def trip (i j k : Nat) := i + 16*j + 256*k

def orient (w i j k : Nat) (c : Int) : Pixel :=
  if i ≤ j then
    if j ≤ k then ⟨w,trip i j k,c⟩
    else if i ≤ k then ⟨w,trip i k j,-c⟩ else ⟨w,trip k i j,c⟩
  else
    if i ≤ k then ⟨w,trip j i k,-c⟩
    else if j ≤ k then ⟨w,trip j k i,c⟩ else ⟨w,trip k j i,-c⟩

def diag (a b c d : Nat) : Strip :=
  [⟨0,0,120⟩,⟨fromEdge a b,0,40⟩,⟨fromEdge a c,0,40⟩,⟨fromEdge a d,0,40⟩,
   ⟨fromEdge b c,0,40⟩,⟨fromEdge b d,0,40⟩,⟨fromEdge c d,0,40⟩,
   ⟨fromEdge a b+fromEdge c d,0,8⟩,⟨fromEdge a c+fromEdge b d,0,8⟩,
   ⟨fromEdge a d+fromEdge b c,0,8⟩]

def stem (x y a b c : Nat) : Strip :=
  [⟨fromEdge b c,0,20⟩,⟨fromEdge x y+fromEdge b c,0,20⟩,
   ⟨fromEdge x a,0,20⟩,⟨fromEdge y a,0,20⟩,
   ⟨fromEdge x a+fromEdge b c,0,4⟩,⟨fromEdge y a+fromEdge b c,0,4⟩]

def plain (x y a b c : Nat) : Strip :=
  [⟨0,0,60⟩,⟨fromEdge x y,0,60⟩] ++ stem x y a b c ++ stem x y b a c ++ stem x y c a b

def twist (x y a b c : Nat) : Strip :=
  [orient 0 x y a 20, orient (fromEdge b c) x y a 4,orient 0 x y b 20,
   orient (fromEdge a c) x y b 4, orient 0 x y c 20, orient (fromEdge a b) x y c 4]

structure Address where
  self : Bool
  key : Nat

def Address.v (u : Address) := vertex (u.key%120)
def Address.atV (u : Address) (i : Nat) := arg5 u.v i

def Address.real (u : Address) : Strip :=
  if u.self then diag (u.atV 1) (u.atV 2) (u.atV 3) (u.atV 4)
  else plain (u.atV 0) (u.atV 1) (u.atV 2) (u.atV 3) (u.atV 4)
def Address.imag (u : Address) : Strip :=
  if u.self then [] else twist (u.atV 0) (u.atV 1) (u.atV 2) (u.atV 3) (u.atV 4)

def left (i : Nat) : Address :=
  match i with
  | 0 => ⟨true,0⟩
  | 1 => ⟨false,0⟩
  | 2 => ⟨false,6⟩
  | 3 => ⟨false,12⟩
  | _ => ⟨false,18⟩

def right (i : Nat) : Address :=
  match i with
  | 0 => ⟨false,0⟩
  | 1 => ⟨true,24⟩
  | 2 => ⟨false,54⟩
  | 3 => ⟨false,78⟩
  | _ => ⟨false,102⟩

def qPaint (q : Mapper) := sweep 0 (fun i => paint q (left i).real) 5

def diagonalPaint (q : Mapper) (i : Nat) :=
  (blend q (left i).real (left i).real).plus (blend q (left i).imag (left i).imag)

def realPaint (q : Mapper) (i : Nat) :=
  (blend q (left i).real (right i).real).minus (blend q (left i).imag (right i).imag)

def imagPaint (q : Mapper) (i : Nat) :=
  (blend q (left i).real (right i).imag).plus (blend q (left i).imag (right i).real)

end Bapat.Five.Tape
