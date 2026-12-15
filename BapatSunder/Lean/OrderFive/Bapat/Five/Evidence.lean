import Bapat.Five.Act
import Bapat.Five.Symbol0
import Bapat.Five.Symbol1
import Bapat.Five.Symbol2
import Bapat.Five.Symbol3
namespace Bapat.Five.Evidence
open Tape
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
def span (L : Strip) := L.all (fun p => box p.w 4)
def healthy (u : Bundle) := (u.w.v == 0 || !(arg5 u.w.v 0 == arg5 u.w.v 1))
theorem strips : every (fun i => (span (left i).real && span (left i).imag) &&
    (span (right i).real && span (right i).imag)) 0 5 := by decide +kernel
theorem smallQ : span Symbols.Q := by decide +kernel
theorem row0 : (span Left0.base && span Left0.reduced) && Left0.groups.all healthy := by decide +kernel
theorem row1 : (span Left1.base && span Left1.reduced) && Left1.groups.all healthy := by decide +kernel
theorem row2 : (span Left2.base && span Left2.reduced) && Left2.groups.all healthy := by decide +kernel
theorem row3 : (span Left3.base && span Left3.reduced) && Left3.groups.all healthy := by decide +kernel
end Bapat.Five.Evidence
