import Bapat.Five.Joint
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem check_8192_128 : every atlas.check 8192 128 := by decide +kernel
theorem check_8320_128 : every atlas.check 8320 128 := by decide +kernel
theorem check_8448_128 : every atlas.check 8448 128 := by decide +kernel
theorem check_8576_128 : every atlas.check 8576 128 := by decide +kernel
theorem check_8704_128 : every atlas.check 8704 128 := by decide +kernel
theorem check_8832_128 : every atlas.check 8832 128 := by decide +kernel
theorem check_8960_128 : every atlas.check 8960 128 := by decide +kernel
theorem check_9088_128 : every atlas.check 9088 128 := by decide +kernel
theorem check_9216_128 : every atlas.check 9216 128 := by decide +kernel
theorem check_9344_128 : every atlas.check 9344 128 := by decide +kernel
theorem check_9472_128 : every atlas.check 9472 128 := by decide +kernel
theorem check_9600_128 : every atlas.check 9600 128 := by decide +kernel
theorem check_9728_128 : every atlas.check 9728 128 := by decide +kernel
theorem check_9856_128 : every atlas.check 9856 128 := by decide +kernel
theorem check_9984_128 : every atlas.check 9984 128 := by decide +kernel
theorem check_10112_128 : every atlas.check 10112 128 := by decide +kernel
theorem check_8192_2048 : every atlas.check 8192 2048 := (joint atlas.check 8192 1024 1024 (joint atlas.check 8192 512 512 (joint atlas.check 8192 256 256 (joint atlas.check 8192 128 128 check_8192_128 check_8320_128) (joint atlas.check 8448 128 128 check_8448_128 check_8576_128)) (joint atlas.check 8704 256 256 (joint atlas.check 8704 128 128 check_8704_128 check_8832_128) (joint atlas.check 8960 128 128 check_8960_128 check_9088_128))) (joint atlas.check 9216 512 512 (joint atlas.check 9216 256 256 (joint atlas.check 9216 128 128 check_9216_128 check_9344_128) (joint atlas.check 9472 128 128 check_9472_128 check_9600_128)) (joint atlas.check 9728 256 256 (joint atlas.check 9728 128 128 check_9728_128 check_9856_128) (joint atlas.check 9984 128 128 check_9984_128 check_10112_128))))

end Bapat.Five.Registry
