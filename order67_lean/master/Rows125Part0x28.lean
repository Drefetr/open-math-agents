import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_21_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.raw 1), (.net 4), (.raw 1), .paid, .paid, .paid]
theorem chunk0_21_0_ok : Covered (grp batch0 21) [71, 79, 87, 95, 103, 111, 119, 127, 199, 207, 215, 223, 231, 239, 247, 255, 327, 335, 343, 351, 359, 367, 375, 383, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch0 21) [71, 79, 87, 95, 103, 111, 119, 127, 199, 207, 215, 223, 231, 239, 247, 255, 327, 335, 343, 351, 359, 367, 375, 383, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk0_21_0 (by decide +kernel)

private def chunk0_22_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk0_22_0_ok : Covered (grp batch0 22) [195, 203, 211, 219, 227, 235, 243, 251, 325, 333, 341, 349, 357, 365, 373, 381] :=
  run_ok (grp batch0 22) [195, 203, 211, 219, 227, 235, 243, 251, 325, 333, 341, 349, 357, 365, 373, 381] chunk0_22_0 (by decide +kernel)

private def chunk0_23_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk0_23_0_ok : Covered (grp batch0 23) [197, 205, 213, 221, 229, 237, 245, 253, 323, 331, 339, 347, 355, 363, 371, 379] :=
  run_ok (grp batch0 23) [197, 205, 213, 221, 229, 237, 245, 253, 323, 331, 339, 347, 355, 363, 371, 379] chunk0_23_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
