import Bapat.Five.Joint
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem check_2048_128 : every atlas.check 2048 128 := by decide +kernel
theorem check_2176_128 : every atlas.check 2176 128 := by decide +kernel
theorem check_2304_128 : every atlas.check 2304 128 := by decide +kernel
theorem check_2432_128 : every atlas.check 2432 128 := by decide +kernel
theorem check_2560_128 : every atlas.check 2560 128 := by decide +kernel
theorem check_2688_128 : every atlas.check 2688 128 := by decide +kernel
theorem check_2816_128 : every atlas.check 2816 128 := by decide +kernel
theorem check_2944_128 : every atlas.check 2944 128 := by decide +kernel
theorem check_3072_128 : every atlas.check 3072 128 := by decide +kernel
theorem check_3200_128 : every atlas.check 3200 128 := by decide +kernel
theorem check_3328_128 : every atlas.check 3328 128 := by decide +kernel
theorem check_3456_128 : every atlas.check 3456 128 := by decide +kernel
theorem check_3584_128 : every atlas.check 3584 128 := by decide +kernel
theorem check_3712_128 : every atlas.check 3712 128 := by decide +kernel
theorem check_3840_128 : every atlas.check 3840 128 := by decide +kernel
theorem check_3968_128 : every atlas.check 3968 128 := by decide +kernel
theorem check_2048_2048 : every atlas.check 2048 2048 := (joint atlas.check 2048 1024 1024 (joint atlas.check 2048 512 512 (joint atlas.check 2048 256 256 (joint atlas.check 2048 128 128 check_2048_128 check_2176_128) (joint atlas.check 2304 128 128 check_2304_128 check_2432_128)) (joint atlas.check 2560 256 256 (joint atlas.check 2560 128 128 check_2560_128 check_2688_128) (joint atlas.check 2816 128 128 check_2816_128 check_2944_128))) (joint atlas.check 3072 512 512 (joint atlas.check 3072 256 256 (joint atlas.check 3072 128 128 check_3072_128 check_3200_128) (joint atlas.check 3328 128 128 check_3328_128 check_3456_128)) (joint atlas.check 3584 256 256 (joint atlas.check 3584 128 128 check_3584_128 check_3712_128) (joint atlas.check 3840 128 128 check_3840_128 check_3968_128))))

end Bapat.Five.Registry
