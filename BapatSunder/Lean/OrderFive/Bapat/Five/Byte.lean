/-! Small arithmetic for the five-point certificate. Everything in this
file is executable by kernel reduction, with no external oracle. -/
namespace Bapat.Five.Tape

def digit (v k : Nat) : Nat := (v >>> (4*k)) % 16

def place (g : Nat) : Nat := 1 <<< (4*g)

def fromEdge (a b : Nat) : Nat :=
  let x := min a b
  let y := max a b
  if x == y then 0 else place (4*x - (x*(x-1))/2 + y - x - 1)

def aWord : Nat := 0x3221110000
def bWord : Nat := 0x4434324321

def spread (w g : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => spread w g k + digit g k * place (digit w k)

def rotate (w g : Nat) : Nat := spread w g 10

def fits (g : Nat) : Bool := g &&& 0xCCCCCCCCCC == 0

def tableKey (p : Nat) : Nat := p % 0x10000000000
def tableClass (p : Nat) : Nat := (p >>> 40) % 256
def tableMap (p : Nat) : Nat := (p >>> 48) % 128

def bucket (g : Nat) := ((g * 0x9e3779b97f4a7c15) >>> 52) % 4096
def slot (g b : Nat) := (((g * 0x629f6fbed82c07cd) >>> 50) + b) % 16384

structure Atlas where
  offset : Nat → Nat
  row : Nat → Nat
  rename : Nat → Nat
  root : Nat → Nat

def Atlas.lookup (p : Atlas) (g : Nat) := p.row (slot g (p.offset (bucket g)))

def Atlas.check (p : Atlas) (i : Nat) : Bool :=
  let d := p.row i
  rotate (p.rename (tableMap d)) (tableKey d) == p.root (tableClass d)

def every (f : Nat → Bool) (a : Nat) : Nat → Bool
  | 0 => true
  | n+1 => every f a n && f (a+n)

def chunk := 192
def margin := 1 <<< chunk

structure Score where
  cost : Nat
  raw : Int

def Score.zero : Score := ⟨0,0⟩
def Score.bad : Score := ⟨margin,0⟩
def Score.plus (x y : Score) : Score := ⟨x.cost+y.cost, x.raw+y.raw⟩
def Score.mul (a : Int) (x : Score) : Score := ⟨(a.natAbs+1)*x.cost, a*x.raw⟩
def Score.minus (x y : Score) : Score := x.plus (Score.mul (-1) y)
def Score.eq (x y : Score) : Bool := (x.cost == y.cost) && (x.raw == y.raw)
def Score.closed (x : Score) := decide (x.cost < margin) && (x.raw == 0)

def point (p : Atlas) (g : Nat) : Score :=
  let d := p.lookup g
  if tableKey d == g then ⟨1, (1 <<< (chunk * tableClass d) : Nat)⟩ else Score.bad

def scores {α : Type} (f : α → Score) : List α → Score
  | [] => Score.zero
  | x::xs => (f x).plus (scores f xs)

def sweep (a : Nat) (f : Nat → Score) : Nat → Score
  | 0 => Score.zero
  | n+1 => (sweep a f n).plus (f (a+n))

end Bapat.Five.Tape
