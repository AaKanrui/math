import Bapat.Five.Residual
import Bapat.Five.Total0
import Bapat.Five.Total1
import Bapat.Five.Total2
import Bapat.Five.LeftTotal0
import Bapat.Five.LeftTotal1
import Bapat.Five.LeftTotal2
import Bapat.Five.LeftTotal3

namespace Bapat.Five.Equations
open Tape

def lhs : Score := (Score.mul 2 Left0.total).minus
  ((Score.mul 5 Left1.total).plus (Score.mul 20 (Left2.total.plus Left3.total)))
def rhs : Score := (Score.mul denominator
  ((Score.mul 2 Data0.total).plus ((Score.mul 2 Data1.total).plus Data2.total))).plus
  (Score.mul 24 value)

def zero : Score := (Score.mul (24*denominator*scale:Int) lhs).minus rhs

theorem closed : zero.closed := by decide +kernel

#print axioms closed
end Bapat.Five.Equations
