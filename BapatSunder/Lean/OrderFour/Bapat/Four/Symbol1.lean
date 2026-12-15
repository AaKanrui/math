import Bapat.Four.Symbols
import Bapat.Four.Left1
namespace Bapat.Four.Symbols
open Tape
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000
theorem check1 : ((sweep 0 (diagonalPaint chart.ink) 4).minus (paint chart.ink Left1.base)).closed := by decide +kernel
end Bapat.Four.Symbols
