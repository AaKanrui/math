import Bapat.Five.Check0
import Bapat.Five.Check1
import Bapat.Five.Check2
import Bapat.Five.Check3
import Bapat.Five.Check4
import Bapat.Five.Check5
import Bapat.Five.Check6
import Bapat.Five.Check7
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem all_ok : every atlas.check 0 16384 := (joint atlas.check 0 8192 8192 (joint atlas.check 0 4096 4096 (joint atlas.check 0 2048 2048 check_0_2048 check_2048_2048) (joint atlas.check 4096 2048 2048 check_4096_2048 check_6144_2048)) (joint atlas.check 8192 4096 4096 (joint atlas.check 8192 2048 2048 check_8192_2048 check_10240_2048) (joint atlas.check 12288 2048 2048 check_12288_2048 check_14336_2048)))
#print axioms all_ok

end Bapat.Five.Registry
