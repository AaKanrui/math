import Bapat.Five.Symbols
import Bapat.Five.Left1
namespace Bapat.Five.Symbols
open Tape
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000
theorem check1 : ((sweep 0 (diagonalPaint chart.ink) 5).minus (paint chart.ink Left1.base)).closed := by decide +kernel
end Bapat.Five.Symbols
