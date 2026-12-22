import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk8_0_0 : List Tree := []
theorem chunk8_0_0_ok : Covered (grp batch8 0) [168, 172, 424, 428] :=
  run_ok (grp batch8 0) [168, 172, 424, 428] chunk8_0_0 (by decide +kernel)

private def chunk8_1_0 : List Tree := [(.raw 1)]
theorem chunk8_1_0_ok : Covered (grp batch8 1) [170, 174, 232, 234, 236, 238, 426, 430, 488, 490, 492, 494] :=
  run_ok (grp batch8 1) [170, 174, 232, 234, 236, 238, 426, 430, 488, 490, 492, 494] chunk8_1_0 (by decide +kernel)

private def chunk8_2_0 : List Tree := []
theorem chunk8_2_0_ok : Covered (grp batch8 2) [176, 180, 432, 436] :=
  run_ok (grp batch8 2) [176, 180, 432, 436] chunk8_2_0 (by decide +kernel)

private def chunk8_3_0 : List Tree := [(.raw 1)]
theorem chunk8_3_0_ok : Covered (grp batch8 3) [178, 182, 240, 242, 244, 246, 434, 438, 496, 498, 500, 502] :=
  run_ok (grp batch8 3) [178, 182, 240, 242, 244, 246, 434, 438, 496, 498, 500, 502] chunk8_3_0 (by decide +kernel)

private def chunk8_4_0 : List Tree := [(.raw 1)]
theorem chunk8_4_0_ok : Covered (grp batch8 4) [167, 175, 183, 191] :=
  run_ok (grp batch8 4) [167, 175, 183, 191] chunk8_4_0 (by decide +kernel)

private def chunk8_5_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk8_5_0_ok : Covered (grp batch8 5) [225, 227, 233, 235, 241, 243, 249, 251, 438, 446] :=
  run_ok (grp batch8 5) [225, 227, 233, 235, 241, 243, 249, 251, 438, 446] chunk8_5_0 (by decide +kernel)

private def chunk8_6_0 : List Tree := [(.fork 2 1 (.raw 1) (.raw 1)), (.raw 1)]
theorem chunk8_6_0_ok : Covered (grp batch8 6) [228, 230, 236, 238, 484, 486, 492, 494] :=
  run_ok (grp batch8 6) [228, 230, 236, 238, 484, 486, 492, 494] chunk8_6_0 (by decide +kernel)

private def chunk8_7_0 : List Tree := [(.fork 2 3 (.fork 0 3 (.fork 6 2 (.raw 6) (.fork 2 1 (.raw 10) (.fork 0 2 (.fork 7 3 (.raw 10) (.raw 6)) (.net 4)))) (.fork 2 2 (.raw 4) (.net 4))) (.fork 0 2 (.raw 6) (.net 6))), (.fork 6 3 (.fork 2 3 (.fork 0 3 (.fork 1 2 (.fork 6 2 (.fork 7 2 (.raw 4) (.fork 0 1 (.raw 11) (.fork 1 1 (.net 4) (.net 4)))) (.net 10)) (.net 4)) (.net 4)) (.net 6)) (.net 10)), (.fork 2 3 (.fork 0 3 (.fork 6 3 (.fork 2 2 (.fork 0 2 (.fork 3 1 (.raw 11) (.fork 5 1 (.net 4) (.fork 5 3 (.net 4) (.net 9)))) (.net 4)) (.net 6)) (.net 10)) (.net 4)) (.net 6)), (.net 4), (.fork 4 3 (.fork 2 3 (.fork 4 2 (.fork 6 3 (.raw 11) (.fork 7 2 (.raw 10) (.fork 2 2 (.fork 5 3 (.raw 10) (.raw 8)) (.raw 11)))) (.fork 7 3 (.fork 6 3 (.raw 8) (.fork 5 3 (.fork 7 2 (.raw 10) (.raw 6)) (.raw 8))) (.net 8))) (.fork 4 1 (.raw 6) (.fork 5 3 (.net 6) (.net 6)))) (.net 8))]
theorem chunk8_7_0_ok : Covered (grp batch8 7) [229, 231, 237, 239, 244] :=
  run_ok (grp batch8 7) [229, 231, 237, 239, 244] chunk8_7_0 (by decide +kernel)

private def chunk8_7_1 : List Tree := [(.fork 2 3 (.fork 4 2 (.fork 0 2 (.fork 6 3 (.fork 2 2 (.fork 6 2 (.raw 11) (.fork 4 1 (.raw 11) (.net 6))) (.fork 6 2 (.net 6) (.net 6))) (.fork 0 1 (.net 10) (.net 10))) (.net 6)) (.net 6)) (.net 6)), (.fork 4 3 (.fork 7 3 (.fork 1 2 (.fork 6 3 (.fork 2 3 (.fork 5 2 (.raw 11) (.fork 7 1 (.raw 9) (.fork 2 2 (.net 9) (.net 6)))) (.net 6)) (.net 10)) (.net 6)) (.net 6)) (.net 8)), (.fork 4 1 (.net 11) (.net 6)), (.fork 7 3 (.fork 2 3 (.fork 4 2 (.fork 5 3 (.fork 6 3 (.net 11) (.fork 2 2 (.net 10) (.net 6))) (.net 6)) (.net 6)) (.net 6)) (.net 6)), (.fork 6 2 (.net 6) (.net 6)), (.fork 6 2 (.net 8) (.net 6)), (.net 6)]
theorem chunk8_7_1_ok : Covered (grp batch8 7) [245, 246, 247, 252, 253, 254, 255] :=
  run_ok (grp batch8 7) [245, 246, 247, 252, 253, 254, 255] chunk8_7_1 (by decide +kernel)

private def chunk8_7_2 : List Tree := [(.fork 1 3 (.fork 8 3 (.fork 1 2 (.fork 0 3 (.raw 9) (.fork 5 2 (.raw 4) (.fork 8 2 (.fork 7 3 (.raw 4) (.raw 5)) (.raw 9)))) (.fork 5 3 (.fork 0 3 (.raw 5) (.fork 7 3 (.fork 5 2 (.raw 4) (.raw 5)) (.raw 5))) (.net 5))) (.fork 1 1 (.raw 12) (.fork 7 3 (.net 12) (.net 4)))) (.net 5)), (.fork 8 3 (.fork 1 3 (.fork 2 2 (.fork 8 2 (.fork 1 2 (.fork 0 2 (.raw 9) (.fork 7 2 (.raw 4) (.net 11))) (.net 5)) (.net 12)) (.net 4)) (.net 5)) (.net 12)), (.fork 5 3 (.fork 8 3 (.fork 1 2 (.fork 7 3 (.fork 0 3 (.net 9) (.fork 8 2 (.net 4) (.net 4))) (.net 4)) (.net 4)) (.net 12)) (.net 4)), (.net 5), (.fork 1 3 (.fork 5 3 (.fork 4 2 (.fork 8 3 (.fork 0 3 (.fork 7 2 (.raw 9) (.fork 5 1 (.raw 11) (.fork 8 2 (.net 11) (.net 4)))) (.net 4)) (.net 12)) (.net 4)) (.net 4)) (.net 5)), (.fork 7 2 (.net 9) (.net 4)), (.fork 8 2 (.net 5) (.net 4)), (.net 4)]
theorem chunk8_7_2_ok : Covered (grp batch8 7) [419, 423, 427, 431, 435, 439, 443, 447] :=
  run_ok (grp batch8 7) [419, 423, 427, 431, 435, 439, 443, 447] chunk8_7_2 (by decide +kernel)

private def chunk8_7_3 : List Tree := [(.fork 8 3 (.fork 6 3 (.fork 0 2 (.raw 12) (.fork 8 1 (.raw 4) (.fork 6 2 (.fork 5 3 (.raw 4) (.raw 12)) (.net 4)))) (.fork 8 2 (.raw 10) (.net 10))) (.fork 6 2 (.raw 12) (.net 12))), (.fork 8 3 (.fork 6 2 (.fork 1 2 (.fork 0 3 (.fork 8 2 (.fork 0 2 (.raw 9) (.fork 1 1 (.raw 9) (.net 9))) (.fork 0 2 (.net 12) (.net 4))) (.fork 6 1 (.net 4) (.net 4))) (.net 4)) (.net 4)) (.net 12)), (.fork 6 3 (.fork 0 3 (.fork 8 2 (.fork 2 2 (.fork 6 2 (.fork 7 3 (.raw 4) (.fork 5 3 (.raw 4) (.fork 8 1 (.raw 4) (.net 4)))) (.fork 8 1 (.net 10) (.net 4))) (.net 4)) (.net 4)) (.net 4)) (.net 10)), (.fork 7 3 (.fork 5 3 (.fork 1 1 (.fork 6 1 (.net 4) (.net 4)) (.net 4)) (.net 4)) (.net 4)), (.fork 8 3 (.fork 6 3 (.fork 0 3 (.fork 8 2 (.fork 6 2 (.fork 3 1 (.raw 9) (.fork 7 1 (.net 4) (.fork 7 3 (.net 4) (.net 11)))) (.net 9)) (.net 9)) (.net 4)) (.net 10)) (.net 12)), (.fork 0 2 (.net 9) (.net 4))]
theorem chunk8_7_3_ok : Covered (grp batch8 7) [481, 483, 485, 487, 489, 491] :=
  run_ok (grp batch8 7) [481, 483, 485, 487, 489, 491] chunk8_7_3 (by decide +kernel)

private def chunk8_7_4 : List Tree := [(.fork 7 2 (.net 4) (.net 4)), (.net 4), (.fork 8 3 (.fork 6 3 (.fork 0 3 (.fork 4 2 (.fork 8 2 (.fork 5 2 (.raw 4) (.fork 0 1 (.raw 9) (.fork 4 1 (.net 4) (.net 4)))) (.net 12)) (.net 4)) (.net 4)) (.net 10)) (.net 12)), (.fork 4 1 (.net 9) (.net 4)), (.fork 4 3 (.fork 2 3 (.fork 8 2 (.fork 4 2 (.fork 2 2 (.fork 6 2 (.raw 9) (.fork 7 2 (.raw 10) (.net 11))) (.net 6)) (.net 8)) (.net 6)) (.net 6)) (.net 8)), (.fork 7 3 (.fork 5 3 (.fork 4 1 (.fork 0 1 (.net 9) (.net 9)) (.net 10)) (.net 9)) (.net 9)), (.fork 7 2 (.net 9) (.net 6)), (.net 9), (.net 4), (.net 4), (.net 6), (.net 9), (.net 6), .paid]
theorem chunk8_7_4_ok : Covered (grp batch8 7) [493, 495, 497, 499, 500, 501, 502, 503, 505, 507, 508, 509, 510, 511] :=
  run_ok (grp batch8 7) [493, 495, 497, 499, 500, 501, 502, 503, 505, 507, 508, 509, 510, 511] chunk8_7_4 (by decide +kernel)

private def chunk8_8_0 : List Tree := [(.fork 8 1 (.raw 1) (.raw 1)), (.raw 1)]
theorem chunk8_8_0_ok : Covered (grp batch8 8) [417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch8 8) [417, 421, 425, 429, 433, 437, 441, 445] chunk8_8_0 (by decide +kernel)

private def chunk8_9_0 : List Tree := []
theorem chunk8_9_0_ok : Covered (grp batch8 9) [420, 422, 428, 430, 436, 444] :=
  run_ok (grp batch8 9) [420, 422, 428, 430, 436, 444] chunk8_9_0 (by decide +kernel)

private def chunk8_10_0 : List Tree := [(.raw 1)]
theorem chunk8_10_0_ok : Covered (grp batch8 10) [496, 498, 504, 506] :=
  run_ok (grp batch8 10) [496, 498, 504, 506] chunk8_10_0 (by decide +kernel)

private def chunk8_11_0 : List Tree := [(.raw 1)]
theorem chunk8_11_0_ok : Covered (grp batch8 11) [167, 175, 183, 191] :=
  run_ok (grp batch8 11) [167, 175, 183, 191] chunk8_11_0 (by decide +kernel)

private def chunk8_12_0 : List Tree := []
theorem chunk8_12_0_ok : Covered (grp batch8 12) [195, 198, 203, 206, 211, 219, 390, 406, 420, 428, 436, 444] :=
  run_ok (grp batch8 12) [195, 198, 203, 206, 211, 219, 390, 406, 420, 428, 436, 444] chunk8_12_0 (by decide +kernel)

private def chunk8_13_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk8_13_0_ok : Covered (grp batch8 13) [199, 207, 214, 215, 222, 223, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch8 13) [199, 207, 214, 215, 222, 223, 417, 421, 425, 429, 433, 437, 441, 445] chunk8_13_0 (by decide +kernel)

private def chunk8_14_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk8_14_0_ok : Covered (grp batch8 14) [225, 227, 233, 235, 241, 243, 249, 251, 398, 414, 422, 430, 438, 446] :=
  run_ok (grp batch8 14) [225, 227, 233, 235, 241, 243, 249, 251, 398, 414, 422, 430, 438, 446] chunk8_14_0 (by decide +kernel)

private def chunk8_15_0 : List Tree := [(.raw 1)]
theorem chunk8_15_0_ok : Covered (grp batch8 15) [228, 230, 236, 238, 462, 484, 486, 492, 494] :=
  run_ok (grp batch8 15) [228, 230, 236, 238, 462, 484, 486, 492, 494] chunk8_15_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
