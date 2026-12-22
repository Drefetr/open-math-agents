import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk9_19_5 : List Tree := [(.fork 6 3 (.fork 2 3 (.fork 8 3 (.fork 8 2 (.fork 6 1 (.raw 6) (.fork 2 1 (.raw 10) (.fork 8 1 (.net 6) (.fork 6 2 (.net 6) (.net 4))))) (.fork 5 3 (.net 4) .paid)) (.fork 5 1 .paid (.fork 0 1 (.fork 2 1 (.fork 5 2 (.fork 6 1 .paid (.raw 10)) .paid) .paid) (.net 4)))) (.net 6)) (.net 10)), (.fork 2 3 (.fork 1 3 (.fork 8 2 (.fork 6 2 (.fork 2 2 (.fork 5 2 (.raw 4) (.fork 0 2 (.raw 5) (.fork 8 1 (.net 4) (.net 4)))) (.fork 0 2 (.net 5) .paid)) (.net 4)) (.net 4)) (.net 5)) (.net 6)), (.fork 8 1 (.net 4) (.net 12)), (.fork 6 1 (.net 4) (.net 10)), (.fork 3 1 (.net 4) (.net 4)), (.fork 8 1 (.net 4) (.net 12)), (.fork 6 1 (.net 4) (.net 10)), (.fork 4 1 (.net 4) (.net 4)), (.net 4), (.net 5), .paid]
theorem chunk9_19_5_ok : Covered (grp batch9 19) [357, 359, 363, 365, 367, 371, 373, 375, 379, 381, 383] :=
  run_ok (grp batch9 19) [357, 359, 363, 365, 367, 371, 373, 375, 379, 381, 383] chunk9_19_5 (by decide +kernel)

private def chunk9_19_6 : List Tree := [(.fork 7 3 (.fork 1 3 (.fork 7 2 (.fork 8 2 (.raw 5) (.fork 1 1 (.raw 12) (.fork 5 3 (.fork 1 2 (.raw 12) (.raw 5)) (.net 9)))) (.fork 5 2 (.raw 11) (.fork 8 2 (.net 11) .paid))) (.net 5)) (.net 11)), (.fork 8 3 (.fork 1 3 (.fork 2 2 (.fork 7 2 (.fork 8 2 (.fork 1 2 (.fork 0 3 (.raw 9) (.fork 7 1 (.raw 9) (.net 4))) (.fork 7 1 (.net 5) .paid)) (.fork 2 1 (.net 4) (.net 4))) (.fork 0 1 .paid (.fork 5 1 (.fork 0 2 (.fork 1 1 (.fork 2 1 .paid (.raw 12)) .paid) .paid) (.net 4)))) (.net 4)) (.net 5)) (.net 12)), (.fork 5 3 (.fork 7 2 (.fork 8 3 (.fork 1 2 (.fork 3 1 (.raw 9) (.fork 0 3 (.net 5) (.net 4))) (.net 4)) (.net 12)) (.net 11)) (.net 4)), (.fork 7 1 (.net 5) (.net 4)), (.fork 5 3 (.fork 7 2 (.fork 8 3 (.fork 1 2 (.fork 4 1 (.raw 9) (.fork 0 3 (.net 5) (.net 4))) (.net 4)) (.net 12)) (.net 11)) (.net 4)), (.fork 7 1 (.net 5) (.net 4)), (.net 4), .paid]
theorem chunk9_19_6_ok : Covered (grp batch9 19) [419, 423, 427, 431, 435, 439, 443, 447] :=
  run_ok (grp batch9 19) [419, 423, 427, 431, 435, 439, 443, 447] chunk9_19_6 (by decide +kernel)

private def chunk9_19_7 : List Tree := [(.fork 8 3 (.fork 6 3 (.fork 7 3 (.fork 8 2 (.fork 7 2 (.raw 10) (.fork 6 1 (.raw 11) (.fork 0 3 (.fork 5 3 (.raw 11) (.raw 9)) (.raw 10)))) (.fork 6 2 (.fork 7 2 (.raw 12) (.fork 0 3 (.net 11) (.raw 12))) (.net 10))) (.fork 8 2 (.fork 6 1 (.raw 11) (.fork 8 1 (.net 11) (.net 11))) (.net 11))) (.net 10)) (.net 12)), (.fork 8 3 (.fork 6 2 (.fork 1 2 (.fork 7 2 (.fork 8 2 (.fork 0 3 (.raw 9) (.fork 6 1 (.raw 9) (.net 4))) (.fork 6 1 (.net 4) (.net 4))) (.net 11)) (.net 4)) (.net 4)) (.net 12)), (.fork 6 3 (.fork 8 2 (.fork 2 2 (.fork 7 2 (.fork 6 2 (.fork 5 3 (.raw 4) (.fork 8 1 (.raw 4) (.net 4))) (.fork 8 1 (.net 4) (.net 4))) (.net 11)) (.net 4)) (.net 4)) (.net 10)), (.fork 7 1 (.fork 2 1 (.fork 8 1 (.net 4) (.net 4)) (.net 4)) (.net 4)), (.fork 7 3 (.fork 8 2 (.fork 6 2 (.fork 5 3 (.fork 0 2 (.net 11) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 11)), (.fork 3 1 (.net 4) (.net 4))]
theorem chunk9_19_7_ok : Covered (grp batch9 19) [481, 483, 485, 487, 489, 491] :=
  run_ok (grp batch9 19) [481, 483, 485, 487, 489, 491] chunk9_19_7 (by decide +kernel)

private def chunk9_19_8 : List Tree := [(.fork 3 1 (.net 4) (.net 4)), .paid, (.fork 7 3 (.fork 8 2 (.fork 6 2 (.fork 5 3 (.fork 0 2 (.net 11) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 11)), (.fork 4 1 (.net 4) (.net 4)), (.fork 4 1 (.net 4) (.net 4)), .paid, (.net 4), .paid, .paid, .paid]
theorem chunk9_19_8_ok : Covered (grp batch9 19) [493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch9 19) [493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk9_19_8 (by decide +kernel)

private def chunk9_20_0 : List Tree := [(.raw 1)]
theorem chunk9_20_0_ok : Covered (grp batch9 20) [225, 227, 233, 235, 241, 243, 249, 251] :=
  run_ok (grp batch9 20) [225, 227, 233, 235, 241, 243, 249, 251] chunk9_20_0 (by decide +kernel)

private def chunk9_21_0 : List Tree := [(.raw 1)]
theorem chunk9_21_0_ok : Covered (grp batch9 21) [417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch9 21) [417, 421, 425, 429, 433, 437, 441, 445] chunk9_21_0 (by decide +kernel)

private def chunk9_22_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.net 1), .paid, .paid, .paid]
theorem chunk9_22_0_ok : Covered (grp batch9 22) [39, 47, 55, 63, 103, 111, 119, 127, 167, 175, 183, 191, 229, 231, 237, 239, 245, 247, 253, 255, 295, 303, 311, 319, 359, 367, 375, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch9 22) [39, 47, 55, 63, 103, 111, 119, 127, 167, 175, 183, 191, 229, 231, 237, 239, 245, 247, 253, 255, 295, 303, 311, 319, 359, 367, 375, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk9_22_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
