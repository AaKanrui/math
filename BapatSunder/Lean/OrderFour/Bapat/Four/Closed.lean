import Bapat.Four.Residual
import Bapat.Four.Total0
import Bapat.Four.Total1
import Bapat.Four.Total2
import Bapat.Four.LeftTotal0
import Bapat.Four.LeftTotal1
import Bapat.Four.LeftTotal2
import Bapat.Four.LeftTotal3

namespace Bapat.Four.Equations
open Tape

def lhs : Score := (Score.mul 2 Left0.total).minus
  ((Score.mul 4 Left1.total).plus (Score.mul 12 (Left2.total.plus Left3.total)))
def rhs : Score := (Score.mul denominator
  (Data0.total.plus ((Score.mul 4 Data1.total).plus Data2.total))).plus
  (Score.mul 24 value)

def zero : Score := (Score.mul (24*denominator*scale:Int) lhs).minus rhs

theorem closed : zero.closed := by decide +kernel

#print axioms closed
end Bapat.Four.Equations
