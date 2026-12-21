import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk9_12_13 : List Tree := [(.fork 8 3 (.fork 6 3 (.fork 4 3 (.fork 2 3 (.fork 0 3 (.fork 8 2 (.fork 6 2 (.fork 4 1 (.raw 6) (.fork 2 1 (.raw 8) (.fork 5 2 (.raw 4) (.fork 0 1 (.raw 9) (.fork 4 2 (.fork 0 2 (.raw 6) (.net 4)) (.net 8)))))) (.fork 0 2 (.fork 2 1 (.raw 9) (.fork 5 2 (.raw 6) (.fork 8 1 (.net 6) (.net 4)))) (.net 4))) (.fork 6 2 (.fork 2 2 (.fork 5 2 (.raw 4) (.net 9)) (.net 6)) (.net 10))) (.fork 8 2 (.fork 6 2 (.fork 5 2 (.raw 4) (.net 4)) (.net 4)) (.net 4))) (.fork 4 1 (.net 6) (.net 6))) (.fork 6 1 (.net 8) (.net 8))) (.fork 4 1 (.net 10) (.net 10))) (.fork 0 2 (.fork 5 2 (.fork 6 1 (.fork 2 1 (.fork 5 1 .paid (.fork 0 1 (.fork 4 1 .paid (.raw 8)) (.raw 8))) (.fork 5 1 .paid (.net 4))) (.fork 2 1 (.fork 5 1 .paid (.net 4)) (.net 4))) (.net 4)) .paid)), (.fork 5 2 (.net 4) (.net 4))]
theorem chunk9_12_13_ok : Covered (grp batch9 12) [373, 375] :=
  run_ok (grp batch9 12) [373, 375] chunk9_12_13 (by decide +kernel)

private def chunk9_12_14 : List Tree := [(.fork 5 3 (.fork 8 3 (.fork 4 3 (.fork 1 3 (.fork 0 3 (.fork 6 2 (.fork 3 2 (.fork 5 2 (.fork 8 2 (.fork 4 1 (.raw 5) (.fork 1 1 (.raw 4) (.fork 0 1 (.raw 5) (.fork 4 2 (.fork 3 1 (.raw 4) (.fork 6 1 (.raw 4) (.net 4))) (.net 4))))) (.fork 3 1 (.net 4) (.net 4))) (.fork 8 1 (.net 4) (.net 4))) (.fork 5 1 (.fork 0 1 (.fork 1 1 .paid .paid) (.fork 0 2 (.fork 1 1 .paid .paid) .paid)) .paid)) (.net 4)) (.net 4)) (.net 5)) (.net 8)) (.net 12)) (.net 4)), (.fork 0 3 (.fork 6 3 (.fork 4 3 (.fork 2 3 (.fork 5 3 (.fork 8 2 (.fork 3 2 (.fork 0 2 (.fork 6 2 (.fork 4 1 (.raw 6) (.fork 2 1 (.raw 8) (.fork 5 1 (.raw 6) (.fork 4 2 (.fork 3 1 (.raw 9) (.fork 8 1 (.raw 6) (.net 5))) (.net 6))))) (.fork 3 1 (.net 9) (.net 5))) (.fork 6 1 (.net 5) (.net 5))) (.fork 0 1 (.fork 5 1 (.fork 2 1 .paid .paid) (.fork 2 1 .paid .paid)) .paid)) (.net 8)) (.net 9)) (.net 6)) (.net 8)) (.net 10)) (.net 5)), (.net 5)]
theorem chunk9_12_14_ok : Covered (grp batch9 12) [379, 381, 383] :=
  run_ok (grp batch9 12) [379, 381, 383] chunk9_12_14 (by decide +kernel)

private def chunk9_12_15 : List Tree := [(.fork 1 3 (.fork 8 3 (.fork 7 2 (.raw 9) (.fork 5 2 (.raw 11) (.fork 1 2 (.fork 8 2 (.raw 11) (.raw 9)) (.net 5)))) (.fork 1 1 (.raw 12) (.fork 7 1 (.net 12) (.fork 1 2 (.net 12) (.net 4))))) (.fork 5 3 (.net 5) .paid)), (.fork 8 3 (.fork 7 3 (.fork 1 3 (.fork 2 2 (.fork 8 2 (.fork 5 2 (.raw 11) (.fork 7 1 (.raw 9) (.fork 2 1 (.net 9) (.net 5)))) (.net 12)) (.net 4)) (.net 5)) (.net 11)) (.net 12)), (.fork 1 3 (.fork 5 3 (.fork 8 3 (.fork 7 3 (.fork 1 2 (.fork 3 1 (.raw 9) (.fork 0 1 (.net 5) (.fork 0 3 (.net 9) (.net 4)))) (.net 4)) (.net 11)) (.net 12)) (.net 4)) (.net 5)), (.net 5), (.fork 7 3 (.fork 1 3 (.fork 5 3 (.fork 4 2 (.fork 8 3 (.fork 7 1 (.raw 9) (.fork 5 1 (.raw 11) (.fork 4 1 (.net 9) (.fork 7 2 (.net 9) (.net 4))))) (.net 12)) (.net 4)) (.net 4)) (.net 5)) (.net 11)), (.fork 4 1 (.net 9) (.net 5)), (.fork 8 2 (.net 5) (.net 4)), (.net 4)]
theorem chunk9_12_15_ok : Covered (grp batch9 12) [419, 423, 427, 431, 435, 439, 443, 447] :=
  run_ok (grp batch9 12) [419, 423, 427, 431, 435, 439, 443, 447] chunk9_12_15 (by decide +kernel)

private def chunk9_12_16 : List Tree := [(.fork 8 3 (.fork 6 3 (.fork 8 2 (.fork 7 3 (.raw 10) (.fork 6 1 (.raw 11) (.fork 0 3 (.fork 5 3 (.raw 11) (.raw 9)) (.raw 10)))) (.fork 6 2 (.fork 7 3 (.raw 12) (.fork 5 3 (.fork 0 3 (.raw 11) (.raw 4)) (.raw 12))) (.net 10))) (.net 10)) (.net 12)), (.fork 8 3 (.fork 6 2 (.fork 1 2 (.fork 7 3 (.fork 8 2 (.fork 7 2 (.raw 9) (.fork 6 1 (.raw 9) (.net 9))) (.fork 6 1 (.net 12) (.net 4))) (.fork 1 1 (.net 11) (.net 11))) (.net 4)) (.net 4)) (.net 12)), (.fork 6 3 (.fork 8 2 (.fork 2 2 (.fork 7 3 (.fork 6 2 (.fork 7 2 (.raw 4) (.fork 8 1 (.raw 4) (.net 4))) (.fork 8 1 (.net 10) (.net 4))) (.fork 2 1 (.net 11) (.net 11))) (.net 4)) (.net 4)) (.net 10)), (.fork 5 3 (.fork 0 3 (.fork 5 2 (.fork 6 1 (.net 4) (.net 11)) (.fork 8 1 (.net 4) .paid)) (.net 4)) (.net 4)), (.fork 8 2 (.fork 6 2 (.fork 5 3 (.fork 0 2 (.net 11) (.net 4)) (.net 4)) (.net 4)) (.net 4)), (.fork 7 2 (.net 9) (.net 4))]
theorem chunk9_12_16_ok : Covered (grp batch9 12) [481, 483, 485, 487, 489, 491] :=
  run_ok (grp batch9 12) [481, 483, 485, 487, 489, 491] chunk9_12_16 (by decide +kernel)

private def chunk9_12_17 : List Tree := [(.fork 7 2 (.net 4) (.net 4)), (.net 4), (.fork 8 3 (.fork 6 3 (.fork 4 2 (.fork 8 2 (.fork 6 2 (.fork 7 2 (.raw 4) (.fork 5 2 (.raw 11) (.net 9))) (.net 10)) (.net 12)) (.net 4)) (.net 10)) (.net 12)), (.fork 6 1 (.net 9) (.net 9)), (.fork 8 1 (.net 4) (.net 4)), (.net 4), (.net 4), (.net 4), (.net 9), .paid]
theorem chunk9_12_17_ok : Covered (grp batch9 12) [493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch9 12) [493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk9_12_17 (by decide +kernel)

private def chunk9_13_0 : List Tree := []
theorem chunk9_13_0_ok : Covered (grp batch9 13) [115, 123] :=
  run_ok (grp batch9 13) [115, 123] chunk9_13_0 (by decide +kernel)

private def chunk9_14_0 : List Tree := [(.fork 6 1 (.raw 1) (.raw 1)), (.raw 1), (.fork 8 1 (.raw 1) (.raw 1)), (.raw 1)]
theorem chunk9_14_0_ok : Covered (grp batch9 14) [225, 227, 233, 235, 241, 243, 249, 251, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch9 14) [225, 227, 233, 235, 241, 243, 249, 251, 417, 421, 425, 429, 433, 437, 441, 445] chunk9_14_0 (by decide +kernel)

private def chunk9_15_0 : List Tree := []
theorem chunk9_15_0_ok : Covered (grp batch9 15) [291, 299, 355, 363] :=
  run_ok (grp batch9 15) [291, 299, 355, 363] chunk9_15_0 (by decide +kernel)

private def chunk9_16_0 : List Tree := []
theorem chunk9_16_0_ok : Covered (grp batch9 16) [293, 301] :=
  run_ok (grp batch9 16) [293, 301] chunk9_16_0 (by decide +kernel)

private def chunk9_17_0 : List Tree := []
theorem chunk9_17_0_ok : Covered (grp batch9 17) [309, 317] :=
  run_ok (grp batch9 17) [309, 317] chunk9_17_0 (by decide +kernel)

private def chunk9_18_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk9_18_0_ok : Covered (grp batch9 18) [39, 47, 55, 63, 167, 175, 183, 191] :=
  run_ok (grp batch9 18) [39, 47, 55, 63, 167, 175, 183, 191] chunk9_18_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
