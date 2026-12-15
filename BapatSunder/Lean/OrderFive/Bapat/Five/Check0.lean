import Bapat.Five.Joint
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem check_0_128 : every atlas.check 0 128 := by decide +kernel
theorem check_128_128 : every atlas.check 128 128 := by decide +kernel
theorem check_256_128 : every atlas.check 256 128 := by decide +kernel
theorem check_384_128 : every atlas.check 384 128 := by decide +kernel
theorem check_512_128 : every atlas.check 512 128 := by decide +kernel
theorem check_640_128 : every atlas.check 640 128 := by decide +kernel
theorem check_768_128 : every atlas.check 768 128 := by decide +kernel
theorem check_896_128 : every atlas.check 896 128 := by decide +kernel
theorem check_1024_128 : every atlas.check 1024 128 := by decide +kernel
theorem check_1152_128 : every atlas.check 1152 128 := by decide +kernel
theorem check_1280_128 : every atlas.check 1280 128 := by decide +kernel
theorem check_1408_128 : every atlas.check 1408 128 := by decide +kernel
theorem check_1536_128 : every atlas.check 1536 128 := by decide +kernel
theorem check_1664_128 : every atlas.check 1664 128 := by decide +kernel
theorem check_1792_128 : every atlas.check 1792 128 := by decide +kernel
theorem check_1920_128 : every atlas.check 1920 128 := by decide +kernel
theorem check_0_2048 : every atlas.check 0 2048 := (joint atlas.check 0 1024 1024 (joint atlas.check 0 512 512 (joint atlas.check 0 256 256 (joint atlas.check 0 128 128 check_0_128 check_128_128) (joint atlas.check 256 128 128 check_256_128 check_384_128)) (joint atlas.check 512 256 256 (joint atlas.check 512 128 128 check_512_128 check_640_128) (joint atlas.check 768 128 128 check_768_128 check_896_128))) (joint atlas.check 1024 512 512 (joint atlas.check 1024 256 256 (joint atlas.check 1024 128 128 check_1024_128 check_1152_128) (joint atlas.check 1280 128 128 check_1280_128 check_1408_128)) (joint atlas.check 1536 256 256 (joint atlas.check 1536 128 128 check_1536_128 check_1664_128) (joint atlas.check 1792 128 128 check_1792_128 check_1920_128))))

end Bapat.Five.Registry
