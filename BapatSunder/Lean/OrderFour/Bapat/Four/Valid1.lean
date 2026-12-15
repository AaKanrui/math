import Bapat.Four.Action6
import Bapat.Four.Data1
namespace Bapat.Four.Data1
open Tape
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
theorem coded : Action6.H.valid model := by decide +kernel
end Bapat.Four.Data1
