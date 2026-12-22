import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk12_27_2 : List Tree := [(.fork 7 1 (.net 4) (.net 4)), (.fork 1 2 (.fork 7 3 (.fork 6 2 (.fork 3 2 (.fork 5 3 (.raw 4) (.net 9)) (.net 4)) (.net 4)) (.net 11)) (.net 5)), (.net 4), (.fork 1 2 (.fork 6 3 (.fork 5 3 (.fork 3 3 (.fork 7 2 (.fork 6 2 (.raw 8) (.net 5)) (.net 5)) (.net 7)) (.net 9)) (.net 10)) (.net 5)), (.net 7), (.net 8), .paid, (.fork 1 2 (.fork 4 3 (.fork 8 2 (.fork 3 2 (.fork 2 3 (.raw 4) (.net 6)) (.net 4)) (.net 4)) (.net 8)) (.net 5))]
theorem chunk12_27_2_ok : Covered (grp batch12 27) [191, 235, 239, 250, 251, 254, 255, 287] :=
  run_ok (grp batch12 27) [191, 235, 239, 250, 251, 254, 255, 287] chunk12_27_2 (by decide +kernel)

private def chunk12_27_3 : List Tree := [(.fork 1 3 (.fork 8 3 (.fork 5 3 (.fork 3 3 (.fork 8 2 (.fork 1 2 (.fork 2 3 (.fork 0 3 (.fork 5 1 (.raw 7) (.fork 3 1 (.raw 9) (.fork 2 2 (.fork 8 1 (.raw 7) (.fork 5 2 (.raw 7) (.net 4))) (.fork 8 1 (.net 9) (.net 4))))) (.fork 5 1 (.net 4) (.fork 3 1 (.raw 9) (.net 4)))) (.fork 3 1 (.net 6) (.fork 5 1 (.net 4) (.net 4)))) (.fork 5 1 (.net 5) (.fork 8 1 (.net 5) (.net 4)))) (.fork 5 1 (.fork 3 1 (.net 4) (.net 4)) (.net 5))) (.fork 2 2 (.net 7) (.net 4))) (.fork 0 2 (.net 9) (.net 4))) (.fork 5 1 (.fork 0 1 .paid .paid) .paid)) (.net 5)), (.net 4), (.fork 8 3 (.fork 6 3 (.fork 3 3 (.fork 2 3 (.fork 4 3 (.fork 8 2 (.raw 6) (.fork 3 2 (.raw 6) (.net 7))) (.fork 8 2 (.fork 6 2 (.raw 8) (.raw 6)) (.net 6))) (.fork 8 2 (.raw 6) (.net 6))) (.fork 6 2 (.net 7) (.net 6))) (.fork 8 2 (.net 10) (.net 6))) (.fork 6 2 (.net 12) (.net 6)))]
theorem chunk12_27_3_ok : Covered (grp batch12 27) [303, 319, 348] :=
  run_ok (grp batch12 27) [303, 319, 348] chunk12_27_3 (by decide +kernel)

private def chunk12_27_4 : List Tree := [(.fork 8 3 (.fork 4 3 (.fork 2 3 (.fork 6 1 (.net 7) (.fork 0 1 (.net 10) (.net 6))) (.net 6)) (.net 8)) (.net 12)), (.fork 3 3 (.fork 2 3 (.fork 8 2 (.fork 6 2 (.fork 4 3 (.fork 3 2 (.net 6) (.net 6)) (.net 8)) (.net 6)) (.net 6)) (.net 6)) (.net 7)), (.net 7), (.fork 8 3 (.fork 6 3 (.fork 5 3 (.fork 3 3 (.fork 2 3 (.fork 0 3 (.fork 8 2 (.fork 6 2 (.fork 5 1 (.raw 4) (.fork 2 1 (.raw 7) (.fork 3 1 (.raw 6) (.fork 0 1 (.raw 9) (.fork 5 2 (.fork 3 2 (.raw 4) (.net 4)) (.net 4)))))) (.fork 2 2 (.fork 0 1 (.raw 9) (.fork 5 2 (.net 4) (.net 4))) (.net 6))) (.fork 5 2 (.fork 3 2 (.fork 2 1 (.raw 4) (.fork 5 1 (.net 4) (.net 4))) (.net 7)) (.net 9))) (.net 4)) (.net 6)) (.net 7)) (.net 9)) (.net 10)) (.net 12))]
theorem chunk12_27_4_ok : Covered (grp batch12 27) [349, 350, 351, 365] :=
  run_ok (grp batch12 27) [349, 350, 351, 365] chunk12_27_4 (by decide +kernel)

private def chunk12_27_5 : List Tree := [(.fork 5 3 (.fork 3 3 (.fork 2 3 (.fork 0 3 (.fork 8 2 (.fork 6 2 (.fork 1 2 (.fork 5 2 (.fork 3 2 (.fork 2 1 (.raw 4) (.fork 3 1 (.net 6) (.fork 5 1 (.net 4) (.fork 0 1 (.raw 6) (.net 4))))) (.fork 0 1 (.net 4) (.net 4))) (.fork 2 1 (.net 4) (.net 4))) (.fork 0 1 .paid .paid)) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 4)), (.fork 6 3 (.fork 4 3 (.fork 3 3 (.fork 8 1 (.net 6) (.fork 5 1 (.net 12) (.net 6))) (.net 7)) (.net 8)) (.net 10)), (.fork 5 1 (.net 6) (.net 6)), (.net 6), .paid, (.fork 1 2 (.fork 8 3 (.fork 2 3 (.fork 0 3 (.fork 7 2 (.fork 8 2 (.raw 8) (.net 5)) (.net 4)) (.net 4)) (.net 6)) (.net 12)) (.net 5)), (.net 4), (.fork 1 2 (.fork 7 3 (.fork 8 2 (.fork 5 2 (.fork 0 3 (.raw 6) (.net 4)) (.net 4)) (.net 4)) (.net 11)) (.net 5)), (.net 6), (.net 6), .paid]
theorem chunk12_27_5_ok : Covered (grp batch12 27) [367, 380, 381, 382, 383, 407, 415, 423, 431, 439, 447] :=
  run_ok (grp batch12 27) [367, 380, 381, 382, 383, 407, 415, 423, 431, 439, 447] chunk12_27_5 (by decide +kernel)

private def chunk12_27_6 : List Tree := [(.fork 6 2 (.fork 7 2 (.fork 4 2 (.fork 2 1 (.net 12) (.net 4)) (.net 4)) (.net 4)) (.net 4)), (.net 4), (.fork 8 3 (.fork 6 3 (.fork 4 3 (.fork 3 1 (.net 6) (.fork 7 1 (.net 7) (.net 6))) (.net 8)) (.net 10)) (.net 12)), (.fork 7 1 (.net 6) (.net 6)), (.net 6), .paid, (.fork 8 3 (.fork 6 3 (.fork 5 3 (.fork 0 3 (.fork 7 3 (.fork 8 2 (.raw 4) (.fork 5 2 (.raw 4) (.net 9))) (.fork 8 2 (.fork 6 2 (.raw 11) (.raw 4)) (.net 4))) (.fork 8 2 (.raw 4) (.net 4))) (.fork 6 2 (.net 9) (.net 4))) (.fork 8 2 (.net 10) (.net 4))) (.fork 6 2 (.net 12) (.net 4))), (.fork 5 3 (.fork 0 3 (.fork 8 2 (.fork 6 2 (.fork 7 3 (.fork 5 2 (.net 4) (.net 4)) (.net 11)) (.net 4)) (.net 4)) (.net 4)) (.net 9)), (.fork 8 3 (.fork 7 3 (.fork 0 3 (.fork 6 1 (.net 9) (.fork 2 1 (.net 10) (.net 4))) (.net 4)) (.net 11)) (.net 12)), (.net 9)]
theorem chunk12_27_6_ok : Covered (grp batch12 27) [469, 471, 476, 477, 478, 479, 481, 483, 485, 487] :=
  run_ok (grp batch12 27) [469, 471, 476, 477, 478, 479, 481, 483, 485, 487] chunk12_27_6 (by decide +kernel)


end Erdos151.Order67.Master.Price125
