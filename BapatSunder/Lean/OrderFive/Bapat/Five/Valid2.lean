import Bapat.Five.Action24
import Bapat.Five.Data2
namespace Bapat.Five.Data2
open Tape
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
theorem coded : Action24.H.valid model := by decide +kernel
end Bapat.Five.Data2
