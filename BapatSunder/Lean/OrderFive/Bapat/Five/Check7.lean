import Bapat.Five.Joint
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem check_14336_128 : every atlas.check 14336 128 := by decide +kernel
theorem check_14464_128 : every atlas.check 14464 128 := by decide +kernel
theorem check_14592_128 : every atlas.check 14592 128 := by decide +kernel
theorem check_14720_128 : every atlas.check 14720 128 := by decide +kernel
theorem check_14848_128 : every atlas.check 14848 128 := by decide +kernel
theorem check_14976_128 : every atlas.check 14976 128 := by decide +kernel
theorem check_15104_128 : every atlas.check 15104 128 := by decide +kernel
theorem check_15232_128 : every atlas.check 15232 128 := by decide +kernel
theorem check_15360_128 : every atlas.check 15360 128 := by decide +kernel
theorem check_15488_128 : every atlas.check 15488 128 := by decide +kernel
theorem check_15616_128 : every atlas.check 15616 128 := by decide +kernel
theorem check_15744_128 : every atlas.check 15744 128 := by decide +kernel
theorem check_15872_128 : every atlas.check 15872 128 := by decide +kernel
theorem check_16000_128 : every atlas.check 16000 128 := by decide +kernel
theorem check_16128_128 : every atlas.check 16128 128 := by decide +kernel
theorem check_16256_128 : every atlas.check 16256 128 := by decide +kernel
theorem check_14336_2048 : every atlas.check 14336 2048 := (joint atlas.check 14336 1024 1024 (joint atlas.check 14336 512 512 (joint atlas.check 14336 256 256 (joint atlas.check 14336 128 128 check_14336_128 check_14464_128) (joint atlas.check 14592 128 128 check_14592_128 check_14720_128)) (joint atlas.check 14848 256 256 (joint atlas.check 14848 128 128 check_14848_128 check_14976_128) (joint atlas.check 15104 128 128 check_15104_128 check_15232_128))) (joint atlas.check 15360 512 512 (joint atlas.check 15360 256 256 (joint atlas.check 15360 128 128 check_15360_128 check_15488_128) (joint atlas.check 15616 128 128 check_15616_128 check_15744_128)) (joint atlas.check 15872 256 256 (joint atlas.check 15872 128 128 check_15872_128 check_16000_128) (joint atlas.check 16128 128 128 check_16128_128 check_16256_128))))

end Bapat.Five.Registry
