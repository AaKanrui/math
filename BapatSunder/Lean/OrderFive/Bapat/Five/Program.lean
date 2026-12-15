import Bapat.Five.Frame

/-! Program for the polynomial side. A nonzero orientation word records
a determinant of three Bloch vectors; products of two such determinants
are contracted into dot coordinates using the 3-by-3 Gram identity. -/

namespace Bapat.Five.Tape
open Registry

def arg5 (q k : Nat) := digit q k % 5

def shift3 (w x y i j k : Nat) := w + fromEdge (arg5 x 0) (arg5 y i) +
  fromEdge (arg5 x 1) (arg5 y j) + fromEdge (arg5 x 2) (arg5 y k)

def minor3 (f : Nat → Score) (w x y : Nat) : Score :=
  let d := fun i j k => f (shift3 w x y i j k)
  (((d 0 1 2).plus (d 1 2 0)).plus (d 2 0 1)).minus
    (((d 0 2 1).plus (d 1 0 2)).plus (d 2 1 0))

def minor4 (f : Nat → Score) (w : Nat) (b : Bool) : Score :=
  let d := if b then 4 else 3
  let term := fun j v => minor3 f (w+fromEdge 0 j) 0x321 v
  (((term 0 (256*d+0x21)).minus (term 1 (256*d+0x20))).plus
    (term 2 (256*d+0x10))).minus (term d 0x210)

structure Residue where
  w : Nat
  b : Bool
  c : Int

def residual (u : List Residue) :=
  scores (fun p => Score.mul p.c (minor4 (point atlas) p.w p.b)) u

structure Pixel where
  w : Nat
  v : Nat
  c : Int

abbrev Strip := List Pixel
abbrev Mapper := Nat → Nat → Score

def pairProd (f : Mapper) (u v : Pixel) : Score :=
  let w := u.w+v.w
  let s := if u.v == 0 then f w v.v
    else if v.v == 0 then f w u.v
    else minor3 (fun z => f z 0) w u.v v.v
  Score.mul (u.c*v.c) s

def paint (f : Mapper) (u : Strip) :=
  scores (fun p => Score.mul p.c (f p.w p.v)) u

def blend (f : Mapper) (u v : Strip) :=
  scores (fun p => scores (pairProd f p) v) u

def orb : Mapper := fun w v => if v == 0 then point atlas w else Score.bad

def sel (a i : Nat) := arg5 (vertex a) (arg5 i 0)

def alter (a v : Nat) :=
  if v == 0 then 0 else sel a v + 16*sel a (v >>> 4) + 256*sel a (v >>> 8)

def pose (u : Pixel) (i : Nat) : Pixel :=
  ⟨rotate (substitute (i%120)) u.w, alter (i%120) u.v, u.c⟩

structure Bundle where
  w : Pixel
  tags : List Nat

def Bundle.merged (u : Bundle) : Pixel := ⟨u.w.w,u.w.v,u.tags.length*u.w.c⟩
def Bundle.pieces (u : Bundle) : Strip := u.tags.map (pose u.w)
def rolling (u : List Bundle) : Strip := u.flatMap Bundle.pieces
def compact (u : List Bundle) : Strip := u.map Bundle.merged

def keep (c a : Nat) :=
  if c == 0 then true else if c == 1 then arg5 (vertex (a%120)) 0 == 0 else
    (arg5 (vertex (a%120)) 0 == 0) && (arg5 (vertex (a%120)) 1 == 1)

def tagcheck (c : Nat) (u : List Bundle) : Bool := u.all (fun p => p.tags.all (keep c))

structure Chart where
  offset : Nat → Nat
  table : Nat → Nat
  width : Nat
  height : Nat

def Chart.pin (z : Chart) (w v : Nat) : Nat :=
  let g := w + (v <<< 40)
  let s := z.offset (((g*0xad6258bba9833405) >>> 54) % z.height)
  ((((g*0xd6e8feb86659fd93) >>> 52)+s) % z.width)

def Chart.ink (z : Chart) (w v : Nat) : Score :=
  let i := z.pin w v
  let e := z.table i
  if ((tableKey e == w) && (e >>> 40 == v)) then
     ⟨1,(1 <<< (chunk*i) : Nat)⟩
  else Score.bad

def copies (p q : Strip) :=
  let match1 := fun (a b : Pixel) => ((a.w == b.w) && (a.v == b.v) && (a.c == b.c))
  (p.length == q.length) && ((p.zip q).all (fun x => match1 x.1 x.2))

end Bapat.Five.Tape
