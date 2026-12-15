import Bapat.Five.Symbols
import Bapat.Five.Left3
namespace Bapat.Five.Symbols
open Tape
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000
theorem check3 : ((sweep 0 (imagPaint chart.ink) 5).minus (paint chart.ink Left3.base)).closed := by decide +kernel
end Bapat.Five.Symbols
