import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk12_0_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk12_0_0_ok : Covered (grp batch12 0) [37, 45, 53, 61, 101, 109, 117, 125, 165, 173, 181, 189, 229, 237, 245, 253, 259, 267, 275, 283, 323, 331, 339, 347, 387, 395, 403, 411, 451, 459, 467, 475] :=
  run_ok (grp batch12 0) [37, 45, 53, 61, 101, 109, 117, 125, 165, 173, 181, 189, 229, 237, 245, 253, 259, 267, 275, 283, 323, 331, 339, 347, 387, 395, 403, 411, 451, 459, 467, 475] chunk12_0_0 (by decide +kernel)

private def chunk12_1_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), .paid, .paid, .paid]
theorem chunk12_1_0_ok : Covered (grp batch12 1) [7, 15, 23, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 135, 143, 151, 159, 167, 175, 183, 191, 199, 207, 215, 223, 231, 239, 247, 255, 263, 271, 279, 287, 295, 303, 311, 319, 327, 335, 343, 351, 359, 367, 375, 383, 391, 399, 407, 415, 423, 431, 439, 447, 455, 463, 471, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch12 1) [7, 15, 23, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 135, 143, 151, 159, 167, 175, 183, 191, 199, 207, 215, 223, 231, 239, 247, 255, 263, 271, 279, 287, 295, 303, 311, 319, 327, 335, 343, 351, 359, 367, 375, 383, 391, 399, 407, 415, 423, 431, 439, 447, 455, 463, 471, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk12_1_0 (by decide +kernel)

private def chunk12_2_0 : List Tree := []
theorem chunk12_2_0_ok : Covered (grp batch12 2) [30, 158] :=
  run_ok (grp batch12 2) [30, 158] chunk12_2_0 (by decide +kernel)

private def chunk12_3_0 : List Tree := [(.fork 0 3 (.fork 4 3 (.fork 3 3 (.fork 0 2 (.fork 2 3 (.fork 1 3 (.raw 4) (.fork 4 2 (.raw 5) (.fork 3 2 (.raw 5) (.raw 4)))) (.fork 4 2 (.raw 6) (.fork 3 2 (.raw 6) (.fork 1 3 (.raw 4) .paid)))) (.fork 4 2 (.fork 3 2 (.fork 2 3 (.raw 5) (.raw 6)) (.fork 2 3 (.raw 4) (.net 4))) (.fork 2 3 (.raw 4) (.net 4)))) (.fork 0 2 (.fork 2 3 (.raw 7) (.fork 1 3 (.raw 7) (.fork 4 1 .paid .paid))) (.fork 2 3 (.net 7) .paid))) (.fork 3 3 (.fork 0 2 (.fork 2 3 (.raw 8) (.fork 1 3 (.raw 8) (.fork 3 1 .paid .paid))) (.fork 2 3 (.net 8) .paid)) (.net 7))) (.fork 4 3 (.fork 3 3 (.fork 2 3 (.raw 4) (.fork 1 3 (.raw 4) .paid)) (.net 4)) (.net 4)))]
theorem chunk12_3_0_ok : Covered (grp batch12 3) [31] :=
  run_ok (grp batch12 3) [31] chunk12_3_0 (by decide +kernel)

private def chunk12_3_1 : List Tree := [(.fork 5 3 (.fork 4 3 (.fork 2 3 (.fork 5 2 (.fork 3 3 (.fork 1 3 (.raw 6) (.fork 4 2 (.raw 5) (.fork 2 2 (.raw 5) (.raw 6)))) (.fork 4 2 (.raw 7) (.fork 2 2 (.raw 7) (.fork 1 3 (.raw 6) .paid)))) (.fork 4 2 (.fork 2 2 (.fork 3 3 (.raw 5) (.raw 7)) (.fork 3 3 (.raw 6) (.net 6))) (.fork 3 3 (.raw 9) (.net 8)))) (.fork 5 2 (.fork 3 3 (.raw 6) (.fork 1 3 (.raw 6) (.fork 4 1 .paid .paid))) (.fork 3 3 (.net 6) .paid))) (.fork 2 3 (.fork 5 2 (.fork 3 3 (.raw 8) (.fork 1 3 (.raw 8) (.fork 2 1 .paid .paid))) (.fork 3 3 (.net 8) .paid)) (.net 6))) (.fork 4 3 (.fork 2 3 (.fork 3 3 (.raw 9) (.fork 1 3 (.raw 9) .paid)) (.net 6)) (.net 8))), (.fork 3 3 (.fork 2 3 (.fork 4 2 (.fork 5 2 (.fork 1 3 (.raw 4) (.net 5)) (.net 4)) (.net 4)) (.net 6)) (.net 7))]
theorem chunk12_3_1_ok : Covered (grp batch12 3) [62, 63] :=
  run_ok (grp batch12 3) [62, 63] chunk12_3_1 (by decide +kernel)

private def chunk12_3_2 : List Tree := [(.fork 6 3 (.fork 2 3 (.fork 1 3 (.fork 6 2 (.fork 4 3 (.fork 3 3 (.raw 5) (.fork 2 2 (.raw 7) (.fork 1 2 (.raw 7) (.raw 5)))) (.fork 2 2 (.raw 8) (.fork 1 2 (.raw 8) (.fork 3 3 (.raw 5) .paid)))) (.fork 2 2 (.fork 1 2 (.fork 4 3 (.raw 7) (.raw 8)) (.fork 4 3 (.raw 5) (.net 5))) (.fork 4 3 (.raw 10) (.net 6)))) (.fork 6 2 (.fork 4 3 (.raw 5) (.fork 3 3 (.raw 5) (.fork 2 1 .paid .paid))) (.fork 4 3 (.net 5) .paid))) (.fork 1 3 (.fork 6 2 (.fork 4 3 (.raw 6) (.fork 3 3 (.raw 6) (.fork 1 1 .paid .paid))) (.fork 4 3 (.net 6) .paid)) (.net 5))) (.fork 2 3 (.fork 1 3 (.fork 4 3 (.raw 10) (.fork 3 3 (.raw 10) .paid)) (.net 5)) (.net 6)))]
theorem chunk12_3_2_ok : Covered (grp batch12 3) [94] :=
  run_ok (grp batch12 3) [94] chunk12_3_2 (by decide +kernel)

private def chunk12_3_3 : List Tree := [(.fork 6 3 (.fork 0 3 (.fork 6 2 (.fork 0 2 (.fork 4 3 (.fork 3 3 (.fork 2 3 (.fork 1 3 (.fork 4 2 (.fork 3 2 (.raw 5) (.fork 2 2 (.raw 5) (.fork 1 2 (.raw 6) (.net 5)))) (.fork 3 2 (.fork 2 2 (.raw 5) (.fork 1 2 (.raw 6) (.net 5))) (.fork 2 1 (.net 7) (.fork 0 1 (.net 5) .paid)))) (.fork 4 2 (.fork 3 2 (.raw 5) (.net 5)) (.net 5))) (.fork 1 3 (.fork 4 2 (.fork 3 2 (.raw 6) (.net 5)) (.net 5)) .paid)) (.fork 2 3 (.fork 1 3 (.fork 4 2 (.fork 2 2 (.raw 7) (.net 5)) (.net 5)) .paid) .paid)) (.fork 3 3 (.fork 2 3 (.fork 1 3 (.fork 3 2 (.fork 2 2 (.raw 8) (.net 5)) (.net 5)) .paid) .paid) .paid)) (.fork 2 3 (.fork 1 3 (.fork 4 2 (.fork 3 2 (.fork 2 2 (.raw 5) (.net 5)) (.net 7)) (.net 8)) .paid) .paid)) (.fork 4 3 (.fork 3 3 (.fork 2 2 (.fork 1 2 (.fork 4 2 (.net 7) (.net 5)) (.net 5)) (.net 6)) .paid) .paid)) (.fork 6 1 (.fork 2 1 (.fork 4 1 .paid .paid) (.fork 1 1 .paid .paid)) .paid)) (.fork 0 1 (.fork 4 1 (.fork 2 1 .paid .paid) (.fork 1 1 .paid .paid)) .paid))]
theorem chunk12_3_3_ok : Covered (grp batch12 3) [95] :=
  run_ok (grp batch12 3) [95] chunk12_3_3 (by decide +kernel)


end Erdos151.Order67.Master.Price125
