import Bapat.Five.Joint
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem check_12288_128 : every atlas.check 12288 128 := by decide +kernel
theorem check_12416_128 : every atlas.check 12416 128 := by decide +kernel
theorem check_12544_128 : every atlas.check 12544 128 := by decide +kernel
theorem check_12672_128 : every atlas.check 12672 128 := by decide +kernel
theorem check_12800_128 : every atlas.check 12800 128 := by decide +kernel
theorem check_12928_128 : every atlas.check 12928 128 := by decide +kernel
theorem check_13056_128 : every atlas.check 13056 128 := by decide +kernel
theorem check_13184_128 : every atlas.check 13184 128 := by decide +kernel
theorem check_13312_128 : every atlas.check 13312 128 := by decide +kernel
theorem check_13440_128 : every atlas.check 13440 128 := by decide +kernel
theorem check_13568_128 : every atlas.check 13568 128 := by decide +kernel
theorem check_13696_128 : every atlas.check 13696 128 := by decide +kernel
theorem check_13824_128 : every atlas.check 13824 128 := by decide +kernel
theorem check_13952_128 : every atlas.check 13952 128 := by decide +kernel
theorem check_14080_128 : every atlas.check 14080 128 := by decide +kernel
theorem check_14208_128 : every atlas.check 14208 128 := by decide +kernel
theorem check_12288_2048 : every atlas.check 12288 2048 := (joint atlas.check 12288 1024 1024 (joint atlas.check 12288 512 512 (joint atlas.check 12288 256 256 (joint atlas.check 12288 128 128 check_12288_128 check_12416_128) (joint atlas.check 12544 128 128 check_12544_128 check_12672_128)) (joint atlas.check 12800 256 256 (joint atlas.check 12800 128 128 check_12800_128 check_12928_128) (joint atlas.check 13056 128 128 check_13056_128 check_13184_128))) (joint atlas.check 13312 512 512 (joint atlas.check 13312 256 256 (joint atlas.check 13312 128 128 check_13312_128 check_13440_128) (joint atlas.check 13568 128 128 check_13568_128 check_13696_128)) (joint atlas.check 13824 256 256 (joint atlas.check 13824 128 128 check_13824_128 check_13952_128) (joint atlas.check 14080 128 128 check_14080_128 check_14208_128))))

end Bapat.Five.Registry
