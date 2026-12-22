import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk12_27_7 : List Tree := [(.fork 6 3 (.fork 7 3 (.fork 5 3 (.fork 8 1 (.net 4) (.fork 3 1 (.net 12) (.net 4))) (.net 9)) (.net 11)) (.net 10)), (.net 4), (.fork 3 1 (.net 4) (.net 4)), .paid, (.fork 8 3 (.fork 6 3 (.fork 7 3 (.fork 5 1 (.net 4) (.fork 4 1 (.net 9) (.net 4))) (.net 11)) (.net 10)) (.net 12)), (.net 4), (.fork 4 1 (.net 4) (.net 4)), .paid, (.fork 8 2 (.fork 7 2 (.fork 5 2 (.fork 4 1 (.net 10) (.net 7)) (.net 7)) (.net 7)) (.net 7)), (.fork 4 1 (.net 9) (.net 9)), (.net 7), .paid, (.fork 7 1 (.net 7) (.net 7)), .paid, .paid, .paid]
theorem chunk12_27_7_ok : Covered (grp batch12 27) [489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch12 27) [489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk12_27_7 (by decide +kernel)

private def chunk12_28_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_28_0_ok : Covered (grp batch12 28) [62, 190, 286, 318, 414, 446] :=
  run_ok (grp batch12 28) [62, 190, 286, 318, 414, 446] chunk12_28_0 (by decide +kernel)

private def chunk12_29_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_29_0_ok : Covered (grp batch12 29) [122, 123, 376, 377, 378, 379] :=
  run_ok (grp batch12 29) [122, 123, 376, 377, 378, 379] chunk12_29_0 (by decide +kernel)

private def chunk12_30_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_30_0_ok : Covered (grp batch12 30) [167, 183, 227, 231, 243, 247] :=
  run_ok (grp batch12 30) [167, 183, 227, 231, 243, 247] chunk12_30_0 (by decide +kernel)

private def chunk12_31_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_31_0_ok : Covered (grp batch12 31) [171, 187, 419, 427, 435, 443] :=
  run_ok (grp batch12 31) [171, 187, 419, 427, 435, 443] chunk12_31_0 (by decide +kernel)

private def chunk12_32_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_32_0_ok : Covered (grp batch12 32) [234, 238, 488, 490, 492, 494] :=
  run_ok (grp batch12 32) [234, 238, 488, 490, 492, 494] chunk12_32_0 (by decide +kernel)

private def chunk12_33_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_33_0_ok : Covered (grp batch12 33) [279, 311, 341, 343, 373, 375] :=
  run_ok (grp batch12 33) [279, 311, 341, 343, 373, 375] chunk12_33_0 (by decide +kernel)

private def chunk12_34_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_34_0_ok : Covered (grp batch12 34) [391, 399, 453, 455, 461, 463] :=
  run_ok (grp batch12 34) [391, 399, 453, 455, 461, 463] chunk12_34_0 (by decide +kernel)

private def chunk12_35_0 : List Tree := [(.fork 1 3 (.fork 5 3 (.fork 3 3 (.fork 2 3 (.fork 0 3 (.fork 1 2 (.fork 5 2 (.raw 4) (.fork 2 2 (.raw 4) (.net 6))) (.fork 5 2 (.fork 3 2 (.raw 5) (.raw 4)) (.net 4))) (.fork 5 2 (.raw 4) (.net 4))) (.fork 3 2 (.net 6) (.net 4))) (.fork 5 2 (.net 7) (.net 4))) (.fork 3 2 (.net 9) (.net 4))) (.net 5)), (.fork 5 2 (.fork 0 2 (.fork 1 2 (.fork 3 2 (.net 6) (.net 4)) (.net 5)) (.net 4)) (.net 4)), (.fork 1 2 (.fork 5 3 (.fork 2 1 (.net 4) (.fork 3 2 (.net 6) (.net 4))) (.net 4)) (.net 5)), (.fork 6 1 (.net 9) (.net 10)), (.net 5), (.fork 3 2 (.fork 2 2 (.fork 1 2 (.fork 5 2 (.net 4) (.net 4)) (.net 5)) (.net 4)) (.net 4)), (.net 4), (.fork 6 1 (.net 7) (.net 10)), (.net 4), (.fork 6 2 (.fork 5 2 (.net 7) (.net 5)) (.net 5)), (.net 5), (.net 5), .paid, (.fork 8 1 (.net 4) (.net 12))]
theorem chunk12_35_0_ok : Covered (grp batch12 35) [47, 63, 111, 126, 127, 175, 191, 235, 239, 250, 251, 254, 255, 287] :=
  run_ok (grp batch12 35) [47, 63, 111, 126, 127, 175, 191, 235, 239, 250, 251, 254, 255, 287] chunk12_35_0 (by decide +kernel)

private def chunk12_35_1 : List Tree := [(.fork 1 2 (.fork 2 3 (.fork 5 1 (.net 7) (.fork 0 2 (.net 9) (.net 4))) (.net 4)) (.net 5)), (.net 4), (.fork 4 3 (.fork 8 3 (.fork 6 3 (.fork 3 3 (.fork 2 3 (.fork 4 2 (.fork 8 2 (.raw 6) (.fork 3 2 (.raw 6) (.net 7))) (.fork 8 2 (.fork 6 2 (.raw 8) (.raw 6)) (.net 6))) (.fork 8 2 (.raw 6) (.net 6))) (.fork 6 2 (.net 7) (.net 6))) (.fork 8 2 (.net 10) (.net 6))) (.fork 6 2 (.net 12) (.net 6))) (.net 8)), (.fork 4 2 (.fork 8 3 (.fork 6 1 (.net 7) (.fork 8 2 (.net 10) (.net 6))) (.net 6)) (.net 8)), (.fork 8 2 (.fork 6 2 (.fork 4 2 (.fork 3 2 (.net 6) (.net 6)) (.net 8)) (.net 6)) (.net 6)), (.net 6), (.fork 8 2 (.fork 6 2 (.fork 5 1 (.net 4) (.fork 3 2 (.net 4) (.net 4))) (.net 4)) (.net 4)), (.fork 8 1 (.net 4) (.net 4)), (.fork 4 2 (.fork 6 3 (.fork 8 1 (.net 6) (.fork 6 2 (.net 12) (.net 6))) (.net 6)) (.net 8)), (.fork 5 1 (.net 6) (.net 6))]
theorem chunk12_35_1_ok : Covered (grp batch12 35) [303, 319, 348, 349, 350, 351, 365, 367, 380, 381] :=
  run_ok (grp batch12 35) [303, 319, 348, 349, 350, 351, 365, 367, 380, 381] chunk12_35_1 (by decide +kernel)

private def chunk12_35_2 : List Tree := [(.net 6), .paid, (.fork 8 2 (.fork 2 2 (.net 4) (.net 4)) (.net 4)), (.net 4), (.fork 8 1 (.net 6) (.net 12)), (.net 4), (.net 4), .paid, (.fork 2 1 (.net 4) (.net 6)), (.net 4), (.fork 3 2 (.fork 2 2 (.fork 4 2 (.fork 8 2 (.net 6) (.net 6)) (.net 8)) (.net 6)) (.net 6)), (.net 6), (.net 6), .paid, (.fork 7 3 (.fork 8 3 (.fork 6 3 (.fork 5 3 (.fork 0 3 (.fork 7 2 (.fork 8 2 (.raw 4) (.fork 5 2 (.raw 4) (.net 9))) (.fork 8 2 (.fork 6 2 (.raw 11) (.raw 4)) (.net 4))) (.fork 8 2 (.raw 4) (.net 4))) (.fork 6 2 (.net 9) (.net 4))) (.fork 8 2 (.net 10) (.net 4))) (.fork 6 2 (.net 12) (.net 4))) (.net 11)), (.fork 8 2 (.fork 6 2 (.fork 7 2 (.fork 5 2 (.net 4) (.net 4)) (.net 11)) (.net 4)) (.net 4))]
theorem chunk12_35_2_ok : Covered (grp batch12 35) [382, 383, 407, 415, 423, 431, 439, 447, 469, 471, 476, 477, 478, 479, 481, 483] :=
  run_ok (grp batch12 35) [382, 383, 407, 415, 423, 431, 439, 447, 469, 471, 476, 477, 478, 479, 481, 483] chunk12_35_2 (by decide +kernel)

private def chunk12_35_3 : List Tree := [(.fork 7 2 (.fork 8 3 (.fork 6 1 (.net 9) (.fork 8 2 (.net 10) (.net 4))) (.net 4)) (.net 11)), (.net 4), (.fork 7 2 (.fork 6 3 (.fork 8 1 (.net 4) (.fork 6 2 (.net 12) (.net 4))) (.net 4)) (.net 11)), (.net 4), (.fork 3 1 (.net 4) (.net 4)), .paid, (.fork 5 2 (.fork 0 2 (.fork 7 2 (.fork 8 2 (.net 4) (.net 4)) (.net 11)) (.net 4)) (.net 4)), (.net 4), (.net 4), .paid, (.fork 5 1 (.net 7) (.net 9)), (.net 9), (.net 7), .paid, (.net 7), .paid, .paid, .paid]
theorem chunk12_35_3_ok : Covered (grp batch12 35) [485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch12 35) [485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk12_35_3 (by decide +kernel)


end Erdos151.Order67.Master.Price125
