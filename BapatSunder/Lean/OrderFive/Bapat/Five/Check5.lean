import Bapat.Five.Joint
namespace Bapat.Five.Registry
open Tape
set_option maxRecDepth 8000
set_option maxHeartbeats 10000000
theorem check_10240_128 : every atlas.check 10240 128 := by decide +kernel
theorem check_10368_128 : every atlas.check 10368 128 := by decide +kernel
theorem check_10496_128 : every atlas.check 10496 128 := by decide +kernel
theorem check_10624_128 : every atlas.check 10624 128 := by decide +kernel
theorem check_10752_128 : every atlas.check 10752 128 := by decide +kernel
theorem check_10880_128 : every atlas.check 10880 128 := by decide +kernel
theorem check_11008_128 : every atlas.check 11008 128 := by decide +kernel
theorem check_11136_128 : every atlas.check 11136 128 := by decide +kernel
theorem check_11264_128 : every atlas.check 11264 128 := by decide +kernel
theorem check_11392_128 : every atlas.check 11392 128 := by decide +kernel
theorem check_11520_128 : every atlas.check 11520 128 := by decide +kernel
theorem check_11648_128 : every atlas.check 11648 128 := by decide +kernel
theorem check_11776_128 : every atlas.check 11776 128 := by decide +kernel
theorem check_11904_128 : every atlas.check 11904 128 := by decide +kernel
theorem check_12032_128 : every atlas.check 12032 128 := by decide +kernel
theorem check_12160_128 : every atlas.check 12160 128 := by decide +kernel
theorem check_10240_2048 : every atlas.check 10240 2048 := (joint atlas.check 10240 1024 1024 (joint atlas.check 10240 512 512 (joint atlas.check 10240 256 256 (joint atlas.check 10240 128 128 check_10240_128 check_10368_128) (joint atlas.check 10496 128 128 check_10496_128 check_10624_128)) (joint atlas.check 10752 256 256 (joint atlas.check 10752 128 128 check_10752_128 check_10880_128) (joint atlas.check 11008 128 128 check_11008_128 check_11136_128))) (joint atlas.check 11264 512 512 (joint atlas.check 11264 256 256 (joint atlas.check 11264 128 128 check_11264_128 check_11392_128) (joint atlas.check 11520 128 128 check_11520_128 check_11648_128)) (joint atlas.check 11776 256 256 (joint atlas.check 11776 128 128 check_11776_128 check_11904_128) (joint atlas.check 12032 128 128 check_12032_128 check_12160_128))))

end Bapat.Five.Registry
