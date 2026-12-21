import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk12_3_9 : List Tree := [(.fork 8 3 (.fork 5 3 (.fork 8 2 (.fork 5 2 (.fork 4 3 (.fork 3 3 (.fork 2 3 (.fork 1 3 (.fork 4 2 (.fork 3 2 (.raw 5) (.fork 2 2 (.raw 5) (.fork 1 2 (.raw 6) (.net 4)))) (.fork 3 2 (.fork 2 2 (.raw 5) (.fork 1 2 (.raw 6) (.net 4))) (.fork 2 1 (.net 7) (.fork 5 1 (.net 4) .paid)))) (.fork 4 2 (.fork 3 2 (.raw 5) (.net 4)) (.net 4))) (.fork 1 3 (.fork 4 2 (.fork 3 2 (.raw 6) (.net 4)) (.net 4)) .paid)) (.fork 2 3 (.fork 1 3 (.fork 4 2 (.fork 2 2 (.raw 7) (.net 4)) (.net 4)) .paid) .paid)) (.fork 3 3 (.fork 2 3 (.fork 1 3 (.fork 3 2 (.fork 2 2 (.raw 8) (.net 4)) (.net 4)) .paid) .paid) .paid)) (.fork 3 3 (.fork 1 3 (.fork 4 2 (.fork 2 2 (.fork 3 2 (.raw 5) (.net 4)) (.net 6)) (.net 8)) .paid) .paid)) (.fork 4 3 (.fork 2 3 (.fork 3 2 (.fork 1 2 (.fork 4 2 (.net 6) (.net 4)) (.net 5)) (.net 7)) .paid) .paid)) (.fork 8 1 (.fork 3 1 (.fork 4 1 .paid .paid) (.fork 1 1 .paid .paid)) .paid)) (.fork 5 1 (.fork 4 1 (.fork 3 1 .paid .paid) (.fork 1 1 .paid .paid)) .paid))]
theorem chunk12_3_9_ok : Covered (grp batch12 3) [318] :=
  run_ok (grp batch12 3) [318] chunk12_3_9 (by decide +kernel)

private def chunk12_3_10 : List Tree := [(.fork 2 2 (.net 4) .paid), (.fork 3 3 (.fork 2 3 (.fork 1 2 (.fork 8 2 (.fork 4 3 (.raw 10) (.net 8)) (.net 5)) (.net 5)) (.net 6)) (.net 7)), (.fork 4 2 (.net 5) .paid), (.fork 4 2 (.net 5) .paid), .paid, (.fork 7 3 (.fork 8 3 (.fork 2 3 (.fork 0 3 (.fork 4 1 (.raw 5) (.fork 1 1 (.raw 8) (.fork 8 2 (.net 8) (.net 4)))) (.net 4)) (.net 6)) (.net 12)) (.net 4))]
theorem chunk12_3_10_ok : Covered (grp batch12 3) [319, 350, 351, 382, 383, 407] :=
  run_ok (grp batch12 3) [319, 350, 351, 382, 383, 407] chunk12_3_10 (by decide +kernel)

private def chunk12_3_11 : List Tree := [(.fork 8 3 (.fork 7 3 (.fork 3 3 (.fork 1 3 (.fork 7 2 (.fork 4 3 (.fork 2 3 (.fork 3 1 (.raw 5) (.fork 1 1 (.raw 7) (.fork 8 2 (.fork 3 2 (.raw 5) (.fork 1 2 (.raw 7) (.net 5))) (.net 12)))) (.fork 8 2 (.fork 3 1 (.raw 6) (.fork 1 1 (.raw 6) (.fork 3 2 (.raw 5) (.net 4)))) (.net 5))) (.fork 8 2 (.fork 3 1 (.raw 8) (.fork 1 1 (.raw 8) (.fork 3 2 (.net 5) (.net 4)))) (.net 5))) (.fork 4 3 (.fork 2 3 (.fork 3 2 (.fork 1 2 (.fork 4 2 (.raw 12) (.net 5)) (.net 4)) (.net 4)) (.net 4)) (.net 4))) (.fork 3 2 (.net 5) (.net 4))) (.fork 1 2 (.net 7) (.net 4))) (.fork 3 1 (.net 4) (.net 5))) (.net 12)), (.fork 2 2 (.net 4) (.net 4)), (.fork 8 2 (.fork 5 2 (.fork 2 2 (.fork 7 2 (.net 4) (.raw 5)) (.net 4)) (.net 5)) (.net 5)), (.net 5), (.net 5)]
theorem chunk12_3_11_ok : Covered (grp batch12 3) [414, 415, 423, 431, 439] :=
  run_ok (grp batch12 3) [414, 415, 423, 431, 439] chunk12_3_11 (by decide +kernel)

private def chunk12_3_12 : List Tree := [(.fork 7 3 (.fork 4 3 (.fork 3 3 (.fork 2 3 (.fork 1 3 (.fork 8 2 (.fork 5 2 (.fork 7 2 (.fork 4 2 (.fork 3 1 (.raw 5) (.fork 2 1 (.raw 5) (.fork 4 1 (.net 6) (.fork 5 1 (.net 6) (.fork 8 1 (.net 4) (.net 4)))))) (.fork 5 1 (.net 8) (.net 5))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.fork 3 1 (.net 4) (.net 4))) (.net 5)) (.net 6)) (.net 7)) (.net 8)) (.net 4)), (.net 4), (.fork 6 2 (.fork 4 2 (.fork 2 2 (.fork 7 2 (.net 12) (.raw 4)) (.net 4)) (.net 4)) (.net 4)), (.net 4), (.fork 7 3 (.fork 8 3 (.fork 6 3 (.fork 4 3 (.fork 3 1 (.raw 6) (.fork 2 1 (.raw 7) (.fork 8 2 (.net 6) (.net 6)))) (.net 8)) (.net 10)) (.net 12)) (.net 6)), (.net 6), (.fork 4 2 (.net 6) (.net 6)), (.net 6)]
theorem chunk12_3_12_ok : Covered (grp batch12 3) [446, 447, 469, 471, 476, 477, 478, 479] :=
  run_ok (grp batch12 3) [446, 447, 469, 471, 476, 477, 478, 479] chunk12_3_12 (by decide +kernel)

private def chunk12_3_13 : List Tree := [(.fork 8 3 (.fork 6 3 (.fork 5 2 (.raw 4) (.fork 0 2 (.raw 9) (.fork 8 2 (.fork 5 3 (.raw 4) (.net 9)) (.net 9)))) (.fork 5 2 (.raw 10) (.net 10))) (.fork 5 3 (.fork 6 2 (.raw 12) (.net 12)) (.net 9))), (.fork 8 3 (.fork 6 3 (.fork 1 2 (.fork 5 3 (.fork 0 3 (.fork 8 1 (.raw 10) (.fork 6 1 (.raw 12) (.fork 1 1 (.net 10) (.net 4)))) (.net 4)) (.net 9)) (.net 4)) (.net 10)) (.net 12)), (.fork 6 3 (.fork 5 3 (.fork 2 2 (.fork 8 3 (.fork 0 3 (.fork 6 1 (.raw 9) (.fork 5 1 (.raw 10) (.fork 2 1 (.net 9) (.net 4)))) (.net 4)) (.net 12)) (.net 4)) (.net 9)) (.net 10)), (.fork 7 2 (.net 9) (.net 4)), (.fork 8 3 (.fork 0 3 (.fork 3 2 (.fork 6 3 (.fork 5 3 (.fork 8 1 (.raw 4) (.fork 0 1 (.raw 12) (.fork 3 1 (.net 4) (.net 4)))) (.net 9)) (.net 10)) (.net 4)) (.net 4)) (.net 12)), (.fork 7 2 (.net 4) (.net 4)), (.fork 7 2 (.net 4) (.net 4)), (.net 4)]
theorem chunk12_3_13_ok : Covered (grp batch12 3) [481, 483, 485, 487, 489, 491, 493, 495] :=
  run_ok (grp batch12 3) [481, 483, 485, 487, 489, 491, 493, 495] chunk12_3_13 (by decide +kernel)

private def chunk12_3_14 : List Tree := [(.fork 5 3 (.fork 0 3 (.fork 4 2 (.fork 8 3 (.fork 6 3 (.fork 5 1 (.raw 4) (.fork 0 1 (.raw 9) (.fork 4 1 (.net 4) (.net 4)))) (.net 10)) (.net 12)) (.net 4)) (.net 4)) (.net 9)), (.fork 7 2 (.net 4) (.net 4)), (.fork 7 2 (.net 4) (.net 4)), (.net 4), (.fork 8 2 (.fork 5 2 (.fork 4 2 (.fork 7 2 (.net 10) (.raw 7)) (.net 7)) (.net 7)) (.net 7)), (.fork 7 2 (.net 9) (.net 9)), (.net 7), (.net 9), (.net 7), (.net 10), (.net 7), .paid]
theorem chunk12_3_14_ok : Covered (grp batch12 3) [497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch12 3) [497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk12_3_14 (by decide +kernel)

private def chunk12_4_0 : List Tree := []
theorem chunk12_4_0_ok : Covered (grp batch12 4) [143, 207] :=
  run_ok (grp batch12 4) [143, 207] chunk12_4_0 (by decide +kernel)

private def chunk12_5_0 : List Tree := []
theorem chunk12_5_0_ok : Covered (grp batch12 5) [151, 215] :=
  run_ok (grp batch12 5) [151, 215] chunk12_5_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
