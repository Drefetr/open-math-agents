import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk12_3_4 : List Tree := [(.fork 4 3 (.fork 1 3 (.fork 2 2 (.fork 6 2 (.fork 3 3 (.raw 9) (.net 7)) (.net 5)) (.net 5)) (.net 5)) (.net 8)), (.fork 3 2 (.net 6) .paid), (.fork 0 3 (.fork 7 3 (.fork 4 3 (.fork 3 3 (.fork 7 2 (.fork 2 3 (.fork 1 3 (.fork 4 1 (.raw 7) (.fork 3 1 (.raw 8) (.fork 0 2 (.fork 4 2 (.raw 7) (.fork 3 2 (.raw 8) (.net 4))) (.net 4)))) (.fork 4 2 (.fork 3 1 (.raw 5) (.fork 4 1 (.net 5) (.net 7))) (.net 4))) (.fork 4 2 (.fork 3 1 (.raw 6) (.fork 4 1 (.net 6) (.net 7))) (.net 4))) (.fork 2 3 (.fork 1 3 (.fork 4 2 (.fork 3 2 (.fork 2 2 (.raw 4) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 4))) (.fork 4 2 (.net 7) (.net 4))) (.fork 3 2 (.net 8) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.net 4)), (.fork 7 3 (.fork 5 3 (.fork 1 3 (.fork 0 3 (.fork 3 1 (.raw 6) (.fork 2 1 (.raw 7) (.fork 5 2 (.net 7) (.net 4)))) (.net 4)) (.net 5)) (.net 9)) (.net 4))]
theorem chunk12_3_4_ok : Covered (grp batch12 3) [126, 127, 159, 175] :=
  run_ok (grp batch12 3) [126, 127, 159, 175] chunk12_3_4 (by decide +kernel)

private def chunk12_3_5 : List Tree := [(.fork 5 3 (.fork 7 3 (.fork 4 3 (.fork 2 3 (.fork 7 2 (.fork 3 3 (.fork 1 3 (.fork 4 1 (.raw 6) (.fork 2 1 (.raw 8) (.fork 5 2 (.fork 4 2 (.raw 6) (.fork 2 2 (.raw 8) (.net 6))) (.net 9)))) (.fork 5 2 (.fork 4 1 (.raw 5) (.fork 2 1 (.raw 5) (.fork 4 2 (.raw 6) (.net 4)))) (.net 5))) (.fork 5 2 (.fork 4 1 (.raw 7) (.fork 2 1 (.raw 7) (.fork 4 2 (.net 6) (.net 4)))) (.net 6))) (.fork 3 3 (.fork 1 3 (.fork 4 2 (.fork 2 2 (.fork 3 2 (.raw 9) (.net 6)) (.net 4)) (.net 4)) (.net 4)) (.net 4))) (.fork 4 2 (.net 6) (.net 4))) (.fork 2 2 (.net 8) (.net 4))) (.fork 4 1 (.net 4) (.net 6))) (.net 9)), (.fork 1 2 (.net 4) (.net 4))]
theorem chunk12_3_5_ok : Covered (grp batch12 3) [190, 191] :=
  run_ok (grp batch12 3) [190, 191] chunk12_3_5 (by decide +kernel)

private def chunk12_3_6 : List Tree := [(.fork 6 3 (.fork 7 3 (.fork 2 3 (.fork 1 3 (.fork 7 2 (.fork 4 3 (.fork 3 3 (.fork 2 1 (.raw 5) (.fork 1 1 (.raw 6) (.fork 6 2 (.fork 2 2 (.raw 5) (.fork 1 2 (.raw 6) (.net 5))) (.net 10)))) (.fork 6 2 (.fork 2 1 (.raw 7) (.fork 1 1 (.raw 7) (.fork 2 2 (.raw 5) (.net 5)))) (.net 5))) (.fork 6 2 (.fork 2 1 (.raw 8) (.fork 1 1 (.raw 8) (.fork 2 2 (.net 5) (.net 5)))) (.net 5))) (.fork 4 3 (.fork 3 3 (.fork 2 2 (.fork 1 2 (.fork 4 2 (.raw 10) (.net 5)) (.net 5)) (.net 5)) (.net 5)) (.net 5))) (.fork 2 2 (.net 5) (.net 5))) (.fork 1 2 (.net 6) (.net 5))) (.fork 2 1 (.net 5) (.net 5))) (.net 10))]
theorem chunk12_3_6_ok : Covered (grp batch12 3) [222] :=
  run_ok (grp batch12 3) [222] chunk12_3_6 (by decide +kernel)

private def chunk12_3_7 : List Tree := [(.fork 7 3 (.fork 4 3 (.fork 3 3 (.fork 2 3 (.fork 1 3 (.fork 6 2 (.fork 0 2 (.fork 7 2 (.fork 4 2 (.fork 3 1 (.raw 5) (.fork 2 1 (.raw 5) (.fork 4 1 (.net 6) (.fork 0 1 (.net 7) (.fork 6 1 (.net 5) (.net 5)))))) (.fork 0 1 (.net 8) (.net 5))) (.fork 4 1 (.net 5) (.net 5))) (.fork 4 1 (.net 5) (.net 5))) (.fork 2 1 (.net 5) (.net 5))) (.net 5)) (.net 6)) (.net 7)) (.net 8)) (.net 5)), (.fork 6 2 (.fork 3 2 (.fork 1 2 (.fork 7 2 (.net 9) (.raw 4)) (.net 4)) (.net 4)) (.net 4)), (.net 4), (.fork 7 3 (.fork 6 3 (.fork 5 3 (.fork 3 3 (.fork 4 1 (.raw 5) (.fork 1 1 (.raw 8) (.fork 6 2 (.net 8) (.net 5)))) (.net 7)) (.net 9)) (.net 10)) (.net 5)), (.net 5), (.fork 3 2 (.net 5) (.net 5)), (.net 5)]
theorem chunk12_3_7_ok : Covered (grp batch12 3) [223, 235, 239, 250, 251, 254, 255] :=
  run_ok (grp batch12 3) [223, 235, 239, 250, 251, 254, 255] chunk12_3_7 (by decide +kernel)

private def chunk12_3_8 : List Tree := [(.fork 8 3 (.fork 3 3 (.fork 1 3 (.fork 8 2 (.fork 4 3 (.fork 2 3 (.raw 5) (.fork 3 2 (.raw 6) (.fork 1 2 (.raw 6) (.raw 5)))) (.fork 3 2 (.raw 8) (.fork 1 2 (.raw 8) (.fork 2 3 (.raw 5) .paid)))) (.fork 3 2 (.fork 1 2 (.fork 4 3 (.raw 6) (.raw 8)) (.fork 4 3 (.raw 5) (.net 5))) (.fork 4 3 (.raw 12) (.net 7)))) (.fork 8 2 (.fork 4 3 (.raw 5) (.fork 2 3 (.raw 5) (.fork 3 1 .paid .paid))) (.fork 4 3 (.net 5) .paid))) (.fork 1 3 (.fork 8 2 (.fork 4 3 (.raw 7) (.fork 2 3 (.raw 7) (.fork 1 1 .paid .paid))) (.fork 4 3 (.net 7) .paid)) (.net 5))) (.fork 3 3 (.fork 1 3 (.fork 4 3 (.raw 12) (.fork 2 3 (.raw 12) .paid)) (.net 5)) (.net 7))), (.fork 4 3 (.fork 1 3 (.fork 3 2 (.fork 8 2 (.fork 2 3 (.raw 4) (.net 6)) (.net 4)) (.net 4)) (.net 5)) (.net 8))]
theorem chunk12_3_8_ok : Covered (grp batch12 3) [286, 287] :=
  run_ok (grp batch12 3) [286, 287] chunk12_3_8 (by decide +kernel)


end Erdos151.Order67.Master.Price125
