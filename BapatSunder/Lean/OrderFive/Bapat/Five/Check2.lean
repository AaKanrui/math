import Bapat.Five.Joint
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem check_4096_128 : every atlas.check 4096 128 := by decide +kernel
theorem check_4224_128 : every atlas.check 4224 128 := by decide +kernel
theorem check_4352_128 : every atlas.check 4352 128 := by decide +kernel
theorem check_4480_128 : every atlas.check 4480 128 := by decide +kernel
theorem check_4608_128 : every atlas.check 4608 128 := by decide +kernel
theorem check_4736_128 : every atlas.check 4736 128 := by decide +kernel
theorem check_4864_128 : every atlas.check 4864 128 := by decide +kernel
theorem check_4992_128 : every atlas.check 4992 128 := by decide +kernel
theorem check_5120_128 : every atlas.check 5120 128 := by decide +kernel
theorem check_5248_128 : every atlas.check 5248 128 := by decide +kernel
theorem check_5376_128 : every atlas.check 5376 128 := by decide +kernel
theorem check_5504_128 : every atlas.check 5504 128 := by decide +kernel
theorem check_5632_128 : every atlas.check 5632 128 := by decide +kernel
theorem check_5760_128 : every atlas.check 5760 128 := by decide +kernel
theorem check_5888_128 : every atlas.check 5888 128 := by decide +kernel
theorem check_6016_128 : every atlas.check 6016 128 := by decide +kernel
theorem check_4096_2048 : every atlas.check 4096 2048 := (joint atlas.check 4096 1024 1024 (joint atlas.check 4096 512 512 (joint atlas.check 4096 256 256 (joint atlas.check 4096 128 128 check_4096_128 check_4224_128) (joint atlas.check 4352 128 128 check_4352_128 check_4480_128)) (joint atlas.check 4608 256 256 (joint atlas.check 4608 128 128 check_4608_128 check_4736_128) (joint atlas.check 4864 128 128 check_4864_128 check_4992_128))) (joint atlas.check 5120 512 512 (joint atlas.check 5120 256 256 (joint atlas.check 5120 128 128 check_5120_128 check_5248_128) (joint atlas.check 5376 128 128 check_5376_128 check_5504_128)) (joint atlas.check 5632 256 256 (joint atlas.check 5632 128 128 check_5632_128 check_5760_128) (joint atlas.check 5888 128 128 check_5888_128 check_6016_128))))

end Bapat.Five.Registry
