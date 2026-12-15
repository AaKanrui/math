import Bapat.Four.Atlas
namespace Bapat.Four.Registry
open Tape
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
theorem all_ok : every atlas.check 0 1024 = true := by decide +kernel
#print axioms all_ok
end Bapat.Four.Registry
