import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk2_10_2 : List Tree := [(.fork 8 3 (.fork 0 2 (.net 11) (.fork 8 2 (.net 5) (.net 4))) (.net 12)), (.net 4), (.fork 8 2 (.raw 10) (.fork 6 2 (.raw 12) (.fork 5 3 (.fork 8 3 (.raw 10) (.net 12)) (.net 12)))), (.fork 8 3 (.fork 6 3 (.fork 1 3 (.fork 6 2 (.fork 1 2 (.fork 8 2 (.fork 7 3 (.raw 9) (.fork 0 3 (.raw 9) (.fork 6 1 (.raw 9) (.net 4)))) (.fork 6 1 (.net 12) (.net 4))) (.fork 5 2 (.net 4) (.net 4))) (.fork 1 1 (.net 9) (.net 4))) (.fork 7 1 .paid (.fork 0 1 .paid (.fork 5 1 (.fork 0 2 (.fork 6 1 .paid .paid) .paid) .paid)))) (.fork 0 1 .paid (.fork 7 1 .paid (.fork 5 1 (.fork 0 2 (.fork 1 1 .paid .paid) .paid) (.net 4))))) (.net 12))]
theorem chunk2_10_2_ok : Covered (grp batch2 10) [443, 447, 481, 483] :=
  run_ok (grp batch2 10) [443, 447, 481, 483] chunk2_10_2 (by decide +kernel)

private def chunk2_10_3 : List Tree := [(.fork 6 3 (.fork 8 3 (.fork 2 3 (.fork 8 2 (.fork 2 2 (.fork 6 2 (.fork 7 3 (.raw 4) (.fork 5 3 (.raw 4) (.fork 8 1 (.raw 4) (.net 4)))) (.fork 8 1 (.net 10) (.net 4))) (.fork 0 2 (.net 9) (.net 4))) (.fork 2 1 (.net 4) (.net 4))) (.fork 7 1 .paid (.fork 5 1 .paid (.fork 0 1 (.fork 5 2 (.fork 6 1 (.fork 7 2 (.fork 8 1 .paid .paid) .paid) .paid) .paid) .paid)))) (.fork 5 1 .paid (.fork 7 1 .paid (.fork 0 1 (.fork 2 1 .paid .paid) (.net 4))))) (.net 10)), (.fork 7 3 (.fork 5 3 (.fork 0 3 (.fork 7 2 (.fork 5 2 (.net 4) (.fork 8 1 (.net 4) (.net 4))) (.fork 2 1 (.fork 8 1 (.net 4) (.net 4)) (.net 4))) (.net 4)) (.net 4)) (.net 4)), (.fork 8 3 (.fork 6 3 (.fork 3 2 (.fork 8 2 (.fork 5 2 (.raw 4) (.fork 0 2 (.raw 9) (.fork 3 1 (.net 4) (.net 4)))) (.fork 0 3 (.net 12) (.net 4))) (.net 4)) (.net 10)) (.net 12)), (.fork 8 2 (.fork 7 2 (.net 9) (.fork 3 1 (.net 4) (.net 4))) (.net 4))]
theorem chunk2_10_3_ok : Covered (grp batch2 10) [485, 487, 489, 491] :=
  run_ok (grp batch2 10) [485, 487, 489, 491] chunk2_10_3 (by decide +kernel)

private def chunk2_10_4 : List Tree := [(.fork 6 2 (.fork 7 2 (.net 4) (.fork 3 1 (.net 4) (.net 4))) (.net 4)), (.net 4), (.fork 8 3 (.fork 6 3 (.fork 4 2 (.fork 8 2 (.fork 5 2 (.raw 4) (.fork 0 2 (.raw 9) (.fork 4 1 (.net 4) (.net 4)))) (.fork 0 3 (.net 12) (.net 4))) (.net 4)) (.net 10)) (.net 12)), (.fork 8 2 (.fork 7 2 (.net 9) (.fork 4 1 (.net 4) (.net 4))) (.net 4)), (.fork 6 2 (.fork 7 2 (.net 4) (.fork 4 1 (.net 4) (.net 4))) (.net 4)), (.net 4), (.fork 8 2 (.fork 7 2 (.net 4) (.net 4)) (.net 4)), (.net 4), (.net 9), .paid]
theorem chunk2_10_4_ok : Covered (grp batch2 10) [493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch2 10) [493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk2_10_4 (by decide +kernel)

private def chunk2_11_0 : List Tree := [(.fork 6 1 (.raw 1) (.raw 1)), (.raw 1), (.fork 8 1 (.raw 1) (.raw 1)), (.raw 1)]
theorem chunk2_11_0_ok : Covered (grp batch2 11) [225, 227, 233, 235, 241, 243, 249, 251, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch2 11) [225, 227, 233, 235, 241, 243, 249, 251, 417, 421, 425, 429, 433, 437, 441, 445] chunk2_11_0 (by decide +kernel)

private def chunk2_12_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 1 (.raw 1) (.raw 1)), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk2_12_0_ok : Covered (grp batch2 12) [225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 417, 421, 425, 429, 433, 437, 440, 441, 442, 444, 445, 446] :=
  run_ok (grp batch2 12) [225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 417, 421, 425, 429, 433, 437, 440, 441, 442, 444, 445, 446] chunk2_12_0 (by decide +kernel)

private def chunk2_13_0 : List Tree := []
theorem chunk2_13_0_ok : Covered (grp batch2 13) [228, 230, 480, 482, 484, 486] :=
  run_ok (grp batch2 13) [228, 230, 480, 482, 484, 486] chunk2_13_0 (by decide +kernel)

private def chunk2_14_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.fork 5 2 (.net 4) (.net 4)), (.raw 1), (.raw 1), (.fork 5 2 (.net 4) (.net 4)), (.raw 1), (.fork 5 2 (.net 6) (.net 6)), (.net 7), (.net 6), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 2 (.net 11) (.net 4)), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 3 1 (.net 9) (.net 4)), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.fork 4 1 (.net 9) (.net 4)), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.fork 4 1 (.net 9) (.net 9)), (.net 11), (.net 11), (.raw 1), (.net 1), (.net 1), .paid]
theorem chunk2_14_0_ok : Covered (grp batch2 14) [229, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch2 14) [229, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk2_14_0 (by decide +kernel)

private def chunk2_15_0 : List Tree := []
theorem chunk2_15_0_ok : Covered (grp batch2 15) [232, 234, 426, 430] :=
  run_ok (grp batch2 15) [232, 234, 426, 430] chunk2_15_0 (by decide +kernel)

private def chunk2_16_0 : List Tree := []
theorem chunk2_16_0_ok : Covered (grp batch2 16) [240, 242, 434, 438] :=
  run_ok (grp batch2 16) [240, 242, 434, 438] chunk2_16_0 (by decide +kernel)

private def chunk2_17_0 : List Tree := []
theorem chunk2_17_0_ok : Covered (grp batch2 17) [424, 428] :=
  run_ok (grp batch2 17) [424, 428] chunk2_17_0 (by decide +kernel)

private def chunk2_18_0 : List Tree := []
theorem chunk2_18_0_ok : Covered (grp batch2 18) [432, 436] :=
  run_ok (grp batch2 18) [432, 436] chunk2_18_0 (by decide +kernel)

private def chunk2_19_0 : List Tree := [(.raw 1)]
theorem chunk2_19_0_ok : Covered (grp batch2 19) [224, 226, 232, 234, 416, 417, 418, 420, 421, 422, 424, 425, 426, 428, 429, 430, 432, 433, 436, 437, 440, 441, 444, 445] :=
  run_ok (grp batch2 19) [224, 226, 232, 234, 416, 417, 418, 420, 421, 422, 424, 425, 426, 428, 429, 430, 432, 433, 436, 437, 440, 441, 444, 445] chunk2_19_0 (by decide +kernel)

private def chunk2_20_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk2_20_0_ok : Covered (grp batch2 20) [225, 227, 233, 235, 240, 241, 242, 243, 248, 249, 250, 251, 434, 438, 442, 446] :=
  run_ok (grp batch2 20) [225, 227, 233, 235, 240, 241, 242, 243, 248, 249, 250, 251, 434, 438, 442, 446] chunk2_20_0 (by decide +kernel)

private def chunk2_21_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.net 6), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 6 2 (.net 8) (.net 1)), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 2 (.net 5) (.net 1)), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 3 1 (.net 9) (.net 1)), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.fork 3 1 (.net 8) (.net 1)), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk2_21_0_ok : Covered (grp batch2 21) [228, 229, 230, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255, 419, 423, 427, 431, 435, 439, 443, 447, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch2 21) [228, 229, 230, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255, 419, 423, 427, 431, 435, 439, 443, 447, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk2_21_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
