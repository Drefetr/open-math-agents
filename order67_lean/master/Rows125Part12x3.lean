import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk12_6_0 : List Tree := [(.fork 5 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 0 3 (.fork 0 1 (.fork 2 3 (.fork 2 2 (.fork 1 2 (.raw 9) (.fork 7 3 (.raw 5) (.fork 5 3 (.raw 11) (.net 5)))) (.fork 5 2 (.raw 11) (.net 6))) (.net 6)) (.raw 1)) (.raw 1))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk12_6_0_ok : Covered (grp batch12 6) [167, 183, 227, 231, 243, 247] :=
  run_ok (grp batch12 6) [167, 183, 227, 231, 243, 247] chunk12_6_0 (by decide +kernel)

private def chunk12_7_0 : List Tree := [(.fork 1 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 5 3 (.fork 5 1 (.fork 3 3 (.fork 3 2 (.fork 1 2 (.raw 4) (.fork 7 3 (.raw 5) (.fork 0 3 (.raw 11) (.net 5)))) (.fork 1 2 (.raw 7) (.net 7))) (.net 7)) (.raw 1)) (.raw 1))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk12_7_0_ok : Covered (grp batch12 7) [171, 187, 419, 427, 435, 443] :=
  run_ok (grp batch12 7) [171, 187, 419, 427, 435, 443] chunk12_7_0 (by decide +kernel)

private def chunk12_8_0 : List Tree := []
theorem chunk12_8_0_ok : Covered (grp batch12 8) [174, 430] :=
  run_ok (grp batch12 8) [174, 430] chunk12_8_0 (by decide +kernel)

private def chunk12_9_0 : List Tree := []
theorem chunk12_9_0_ok : Covered (grp batch12 9) [186, 442] :=
  run_ok (grp batch12 9) [186, 442] chunk12_9_0 (by decide +kernel)

private def chunk12_10_0 : List Tree := []
theorem chunk12_10_0_ok : Covered (grp batch12 10) [205, 434] :=
  run_ok (grp batch12 10) [205, 434] chunk12_10_0 (by decide +kernel)

private def chunk12_11_0 : List Tree := []
theorem chunk12_11_0_ok : Covered (grp batch12 11) [211, 428] :=
  run_ok (grp batch12 11) [211, 428] chunk12_11_0 (by decide +kernel)

private def chunk12_12_0 : List Tree := []
theorem chunk12_12_0_ok : Covered (grp batch12 12) [218, 219] :=
  run_ok (grp batch12 12) [218, 219] chunk12_12_0 (by decide +kernel)

private def chunk12_13_0 : List Tree := []
theorem chunk12_13_0_ok : Covered (grp batch12 13) [220, 221] :=
  run_ok (grp batch12 13) [220, 221] chunk12_13_0 (by decide +kernel)

private def chunk12_14_0 : List Tree := []
theorem chunk12_14_0_ok : Covered (grp batch12 14) [225, 229, 241, 245] :=
  run_ok (grp batch12 14) [225, 229, 241, 245] chunk12_14_0 (by decide +kernel)

private def chunk12_15_0 : List Tree := [(.fork 5 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 6 3 (.fork 6 1 (.fork 4 3 (.fork 4 2 (.fork 3 2 (.raw 9) (.fork 7 3 (.raw 7) (.fork 5 3 (.raw 11) (.net 7)))) (.fork 5 2 (.raw 11) (.net 8))) (.net 8)) (.raw 1)) (.raw 1))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk12_15_0_ok : Covered (grp batch12 15) [233, 237, 248, 249, 252, 253] :=
  run_ok (grp batch12 15) [233, 237, 248, 249, 252, 253] chunk12_15_0 (by decide +kernel)

private def chunk12_16_0 : List Tree := [(.fork 6 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 5 3 (.fork 5 1 (.fork 1 3 (.fork 1 2 (.fork 3 2 (.raw 10) (.fork 7 3 (.raw 7) (.fork 6 3 (.raw 11) (.net 7)))) (.fork 6 2 (.raw 11) (.net 5))) (.net 5)) (.raw 1)) (.raw 1))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk12_16_0_ok : Covered (grp batch12 16) [234, 238, 488, 490, 492, 494] :=
  run_ok (grp batch12 16) [234, 238, 488, 490, 492, 494] chunk12_16_0 (by decide +kernel)

private def chunk12_17_0 : List Tree := [(.fork 8 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 0 3 (.fork 0 1 (.fork 1 3 (.fork 1 2 (.fork 2 2 (.raw 12) (.fork 7 3 (.raw 6) (.fork 8 3 (.raw 11) (.net 6)))) (.fork 8 2 (.raw 11) (.net 5))) (.net 5)) (.raw 1)) (.raw 1))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk12_17_0_ok : Covered (grp batch12 17) [391, 399, 453, 455, 461, 463] :=
  run_ok (grp batch12 17) [391, 399, 453, 455, 461, 463] chunk12_17_0 (by decide +kernel)

private def chunk12_18_0 : List Tree := [(.fork 2 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 8 3 (.fork 8 1 (.fork 4 3 (.fork 4 2 (.fork 2 2 (.raw 4) (.fork 7 3 (.raw 6) (.fork 0 3 (.raw 11) (.net 6)))) (.fork 2 2 (.raw 8) (.net 8))) (.net 8)) (.raw 1)) (.raw 1))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk12_18_0_ok : Covered (grp batch12 18) [405, 413, 421, 429, 437, 445] :=
  run_ok (grp batch12 18) [405, 413, 421, 429, 437, 445] chunk12_18_0 (by decide +kernel)

private def chunk12_19_0 : List Tree := []
theorem chunk12_19_0_ok : Covered (grp batch12 19) [406, 438] :=
  run_ok (grp batch12 19) [406, 438] chunk12_19_0 (by decide +kernel)

private def chunk12_20_0 : List Tree := []
theorem chunk12_20_0_ok : Covered (grp batch12 20) [412, 444] :=
  run_ok (grp batch12 20) [412, 444] chunk12_20_0 (by decide +kernel)

private def chunk12_21_0 : List Tree := []
theorem chunk12_21_0_ok : Covered (grp batch12 21) [417, 425, 433, 441] :=
  run_ok (grp batch12 21) [417, 425, 433, 441] chunk12_21_0 (by decide +kernel)

private def chunk12_22_0 : List Tree := []
theorem chunk12_22_0_ok : Covered (grp batch12 22) [449, 451, 457, 459] :=
  run_ok (grp batch12 22) [449, 451, 457, 459] chunk12_22_0 (by decide +kernel)

private def chunk12_23_0 : List Tree := [(.fork 8 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 6 3 (.fork 6 1 (.fork 3 3 (.fork 3 2 (.fork 4 2 (.raw 12) (.fork 7 3 (.raw 8) (.fork 8 3 (.raw 11) (.net 8)))) (.fork 8 2 (.raw 11) (.net 7))) (.net 7)) (.raw 1)) (.raw 1))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk12_23_0_ok : Covered (grp batch12 23) [465, 467, 472, 473, 474, 475] :=
  run_ok (grp batch12 23) [465, 467, 472, 473, 474, 475] chunk12_23_0 (by decide +kernel)

private def chunk12_24_0 : List Tree := [(.fork 6 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 8 3 (.fork 8 1 (.fork 2 3 (.fork 2 2 (.fork 4 2 (.raw 10) (.fork 7 3 (.raw 8) (.fork 6 3 (.raw 11) (.net 8)))) (.fork 6 2 (.raw 11) (.net 6))) (.net 6)) (.raw 1)) (.raw 1))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk12_24_0_ok : Covered (grp batch12 24) [468, 470, 496, 498, 500, 502] :=
  run_ok (grp batch12 24) [468, 470, 496, 498, 500, 502] chunk12_24_0 (by decide +kernel)

private def chunk12_25_0 : List Tree := []
theorem chunk12_25_0_ok : Covered (grp batch12 25) [480, 482, 484, 486] :=
  run_ok (grp batch12 25) [480, 482, 484, 486] chunk12_25_0 (by decide +kernel)

private def chunk12_26_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_26_0_ok : Covered (grp batch12 26) [31, 94, 95, 159, 222, 223] :=
  run_ok (grp batch12 26) [31, 94, 95, 159, 222, 223] chunk12_26_0 (by decide +kernel)

private def chunk12_27_0 : List Tree := [(.fork 1 3 (.fork 5 3 (.fork 3 3 (.fork 2 3 (.fork 0 3 (.fork 1 2 (.fork 5 2 (.raw 4) (.fork 2 2 (.raw 4) (.fork 3 2 (.raw 6) (.fork 0 2 (.raw 6) .paid)))) (.fork 5 2 (.fork 3 2 (.raw 5) (.fork 0 2 (.raw 5) (.raw 4))) (.fork 2 2 (.fork 3 2 (.raw 5) (.raw 4)) (.fork 3 2 (.raw 6) (.net 6))))) (.fork 5 2 (.raw 4) (.fork 2 2 (.raw 4) (.net 6)))) (.fork 0 2 (.raw 6) (.fork 3 2 (.fork 1 2 (.raw 6) (.net 5)) (.net 4)))) (.fork 0 3 (.fork 2 2 (.raw 7) (.fork 5 2 (.fork 1 2 (.raw 7) (.net 5)) (.net 6))) (.net 4))) (.fork 2 3 (.fork 3 3 (.fork 0 2 (.raw 9) (.fork 3 2 (.fork 1 2 (.raw 9) (.net 5)) (.net 4))) (.fork 2 2 (.net 7) .paid)) (.net 6))) (.fork 5 3 (.fork 3 3 (.fork 2 3 (.fork 0 3 (.fork 5 2 (.fork 3 2 (.raw 5) (.fork 0 2 (.raw 5) (.raw 4))) (.fork 2 2 (.fork 3 2 (.raw 5) (.raw 4)) (.net 6))) (.net 4)) (.net 5)) (.net 5)) (.net 5)))]
theorem chunk12_27_0_ok : Covered (grp batch12 27) [47] :=
  run_ok (grp batch12 27) [47] chunk12_27_0 (by decide +kernel)

private def chunk12_27_1 : List Tree := [(.fork 3 3 (.fork 2 3 (.fork 5 2 (.fork 4 2 (.fork 1 2 (.raw 4) (.net 5)) (.net 4)) (.net 4)) (.net 6)) (.net 7)), (.fork 1 3 (.fork 6 3 (.fork 2 3 (.fork 0 3 (.fork 6 2 (.fork 1 2 (.fork 5 3 (.fork 3 3 (.fork 2 1 (.raw 4) (.fork 0 1 (.raw 6) (.fork 5 2 (.fork 6 1 (.raw 4) (.fork 2 2 (.raw 4) (.net 4))) (.fork 6 1 (.net 6) (.net 4))))) (.fork 2 1 (.net 7) (.fork 0 1 (.raw 6) (.net 4)))) (.fork 0 1 (.net 9) (.fork 2 1 (.net 4) (.net 4)))) (.fork 2 1 (.net 5) (.fork 6 1 (.net 5) (.net 4)))) (.fork 2 1 (.fork 0 1 (.net 4) (.net 4)) (.net 5))) (.fork 5 2 (.net 4) (.net 4))) (.fork 3 2 (.net 6) (.net 4))) (.fork 2 1 (.fork 0 1 .paid .paid) .paid)) (.net 5)), (.fork 1 2 (.fork 4 3 (.fork 6 2 (.fork 5 2 (.fork 3 3 (.raw 6) (.net 7)) (.net 5)) (.net 5)) (.net 8)) (.net 5)), (.net 6), (.fork 5 3 (.fork 0 3 (.fork 7 2 (.fork 3 2 (.fork 1 2 (.raw 6) (.net 5)) (.net 4)) (.net 4)) (.net 4)) (.net 9))]
theorem chunk12_27_1_ok : Covered (grp batch12 27) [63, 111, 126, 127, 175] :=
  run_ok (grp batch12 27) [63, 111, 126, 127, 175] chunk12_27_1 (by decide +kernel)


end Erdos151.Order67.Master.Price125
