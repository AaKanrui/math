import Bapat.Five.Joint
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem check_6144_128 : every atlas.check 6144 128 := by decide +kernel
theorem check_6272_128 : every atlas.check 6272 128 := by decide +kernel
theorem check_6400_128 : every atlas.check 6400 128 := by decide +kernel
theorem check_6528_128 : every atlas.check 6528 128 := by decide +kernel
theorem check_6656_128 : every atlas.check 6656 128 := by decide +kernel
theorem check_6784_128 : every atlas.check 6784 128 := by decide +kernel
theorem check_6912_128 : every atlas.check 6912 128 := by decide +kernel
theorem check_7040_128 : every atlas.check 7040 128 := by decide +kernel
theorem check_7168_128 : every atlas.check 7168 128 := by decide +kernel
theorem check_7296_128 : every atlas.check 7296 128 := by decide +kernel
theorem check_7424_128 : every atlas.check 7424 128 := by decide +kernel
theorem check_7552_128 : every atlas.check 7552 128 := by decide +kernel
theorem check_7680_128 : every atlas.check 7680 128 := by decide +kernel
theorem check_7808_128 : every atlas.check 7808 128 := by decide +kernel
theorem check_7936_128 : every atlas.check 7936 128 := by decide +kernel
theorem check_8064_128 : every atlas.check 8064 128 := by decide +kernel
theorem check_6144_2048 : every atlas.check 6144 2048 := (joint atlas.check 6144 1024 1024 (joint atlas.check 6144 512 512 (joint atlas.check 6144 256 256 (joint atlas.check 6144 128 128 check_6144_128 check_6272_128) (joint atlas.check 6400 128 128 check_6400_128 check_6528_128)) (joint atlas.check 6656 256 256 (joint atlas.check 6656 128 128 check_6656_128 check_6784_128) (joint atlas.check 6912 128 128 check_6912_128 check_7040_128))) (joint atlas.check 7168 512 512 (joint atlas.check 7168 256 256 (joint atlas.check 7168 128 128 check_7168_128 check_7296_128) (joint atlas.check 7424 128 128 check_7424_128 check_7552_128)) (joint atlas.check 7680 256 256 (joint atlas.check 7680 128 128 check_7680_128 check_7808_128) (joint atlas.check 7936 128 128 check_7936_128 check_8064_128))))

end Bapat.Five.Registry
