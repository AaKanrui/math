import Bapat.Five.Symbols
import Bapat.Five.Left2
namespace Bapat.Five.Symbols
open Tape
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000
theorem check2 : ((sweep 0 (realPaint chart.ink) 5).minus (paint chart.ink Left2.base)).closed := by decide +kernel
end Bapat.Five.Symbols
