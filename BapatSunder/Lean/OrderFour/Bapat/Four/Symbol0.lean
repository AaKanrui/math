import Bapat.Four.Symbols
import Bapat.Four.Left0
namespace Bapat.Four.Symbols
open Tape
set_option maxHeartbeats 90000000
set_option maxRecDepth 20000
theorem check0 : ((blend chart.ink Q Q).minus (paint chart.ink Left0.base)).closed := by decide +kernel
end Bapat.Four.Symbols
