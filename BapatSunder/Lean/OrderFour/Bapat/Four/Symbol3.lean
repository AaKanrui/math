import Bapat.Four.Symbols
import Bapat.Four.Left3
namespace Bapat.Four.Symbols
open Tape
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000
theorem check3 : ((sweep 0 (imagPaint chart.ink) 4).minus (paint chart.ink Left3.base)).closed := by decide +kernel
end Bapat.Four.Symbols
