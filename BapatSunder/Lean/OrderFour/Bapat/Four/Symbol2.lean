import Bapat.Four.Symbols
import Bapat.Four.Left2
namespace Bapat.Four.Symbols
open Tape
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000
theorem check2 : ((sweep 0 (realPaint chart.ink) 4).minus (paint chart.ink Left2.base)).closed := by decide +kernel
end Bapat.Four.Symbols
