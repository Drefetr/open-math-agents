import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk7_14_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 2 1 (.raw 1) (.net 4)), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 5 2 (.net 6) (.net 1)), (.net 7), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 1 (.raw 1) (.net 4)), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.fork 7 2 (.net 9) (.net 1)), (.net 7)]
theorem chunk7_14_0_ok : Covered (grp batch7 14) [161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 184, 185, 186, 187, 188, 189, 190, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 248, 249, 250, 251, 252, 253, 254, 255, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 440, 441, 442, 443, 444, 445, 446, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506] :=
  run_ok (grp batch7 14) [161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 184, 185, 186, 187, 188, 189, 190, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 248, 249, 250, 251, 252, 253, 254, 255, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 440, 441, 442, 443, 444, 445, 446, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506] chunk7_14_0 (by decide +kernel)

private def chunk7_14_1 : List Tree := [.paid, (.raw 1), .paid, .paid, .paid]
theorem chunk7_14_1_ok : Covered (grp batch7 14) [507, 508, 509, 510, 511] :=
  run_ok (grp batch7 14) [507, 508, 509, 510, 511] chunk7_14_1 (by decide +kernel)


end Erdos151.Order67.Master.Price125
