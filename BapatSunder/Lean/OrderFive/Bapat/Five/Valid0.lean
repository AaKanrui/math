import Bapat.Five.Action12
import Bapat.Five.Data0
namespace Bapat.Five.Data0
open Tape
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
theorem coded : Action12.H.valid model := by decide +kernel
end Bapat.Five.Data0
