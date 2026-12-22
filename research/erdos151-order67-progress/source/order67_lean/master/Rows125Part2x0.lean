import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk2_0_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk2_0_0_ok : Covered (grp batch2 0) [449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch2 0) [449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk2_0_0 (by decide +kernel)

private def chunk2_1_0 : List Tree := [(.raw 1)]
theorem chunk2_1_0_ok : Covered (grp batch2 1) [464, 466, 468, 470, 472, 474, 476, 478] :=
  run_ok (grp batch2 1) [464, 466, 468, 470, 472, 474, 476, 478] chunk2_1_0 (by decide +kernel)

private def chunk2_2_0 : List Tree := [(.raw 1)]
theorem chunk2_2_0_ok : Covered (grp batch2 2) [480, 482, 484, 486, 488, 490, 492, 494] :=
  run_ok (grp batch2 2) [480, 482, 484, 486, 488, 490, 492, 494] chunk2_2_0 (by decide +kernel)

private def chunk2_3_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk2_3_0_ok : Covered (grp batch2 3) [208, 209, 210, 211, 212, 213, 214, 215, 216, 218, 220, 222, 240, 241, 242, 243, 244, 245, 246, 247, 464, 466, 468, 470, 472, 474, 476, 478] :=
  run_ok (grp batch2 3) [208, 209, 210, 211, 212, 213, 214, 215, 216, 218, 220, 222, 240, 241, 242, 243, 244, 245, 246, 247, 464, 466, 468, 470, 472, 474, 476, 478] chunk2_3_0 (by decide +kernel)

private def chunk2_4_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk2_4_0_ok : Covered (grp batch2 4) [217, 219, 221, 223, 248, 249, 250, 251, 252, 253, 254, 255, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch2 4) [217, 219, 221, 223, 248, 249, 250, 251, 252, 253, 254, 255, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk2_4_0 (by decide +kernel)

private def chunk2_5_0 : List Tree := [(.raw 1)]
theorem chunk2_5_0_ok : Covered (grp batch2 5) [193, 195, 197, 199, 201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223] :=
  run_ok (grp batch2 5) [193, 195, 197, 199, 201, 203, 205, 207, 209, 211, 213, 215, 217, 219, 221, 223] chunk2_5_0 (by decide +kernel)

private def chunk2_6_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk2_6_0_ok : Covered (grp batch2 6) [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch2 6) [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk2_6_0 (by decide +kernel)

private def chunk2_7_0 : List Tree := [(.raw 1)]
theorem chunk2_7_0_ok : Covered (grp batch2 7) [448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478] :=
  run_ok (grp batch2 7) [448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478] chunk2_7_0 (by decide +kernel)

private def chunk2_8_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.net 10), (.net 10), .paid]
theorem chunk2_8_0_ok : Covered (grp batch2 8) [449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch2 8) [449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 469, 471, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk2_8_0 (by decide +kernel)

private def chunk2_9_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk2_9_0_ok : Covered (grp batch2 9) [63, 167, 175, 183, 191] :=
  run_ok (grp batch2 9) [63, 167, 175, 183, 191] chunk2_9_0 (by decide +kernel)

private def chunk2_10_0 : List Tree := [(.net 9), (.fork 6 2 (.raw 6) (.fork 2 1 (.raw 10) (.fork 0 3 (.fork 2 2 (.raw 10) (.fork 6 3 (.raw 6) (.fork 0 2 (.fork 7 3 (.fork 2 3 (.raw 10) (.fork 5 1 (.fork 7 1 .paid (.raw 6)) (.raw 6))) (.raw 6)) (.raw 6)))) (.net 4)))), (.fork 6 3 (.fork 2 3 (.fork 1 2 (.fork 2 2 (.fork 7 2 (.raw 10) (.fork 6 1 (.raw 11) (.fork 1 1 (.net 10) (.net 4)))) (.net 6)) (.net 4)) (.net 6)) (.net 10)), (.fork 2 3 (.fork 0 3 (.fork 3 2 (.fork 6 3 (.fork 7 2 (.raw 4) (.fork 0 1 (.raw 11) (.fork 3 1 (.net 4) (.net 9)))) (.net 10)) (.net 4)) (.net 4)) (.net 6)), (.fork 6 2 (.fork 5 2 (.net 4) (.net 4)) (.net 4)), (.fork 2 3 (.fork 0 3 (.fork 4 2 (.fork 6 3 (.fork 7 2 (.raw 4) (.fork 0 1 (.raw 11) (.fork 4 1 (.net 4) (.net 9)))) (.net 10)) (.net 4)) (.net 4)) (.net 6)), (.fork 6 2 (.fork 5 2 (.net 4) (.net 4)) (.net 4)), (.fork 6 3 (.fork 5 2 (.net 11) (.fork 6 2 (.net 6) (.net 6))) (.net 10))]
theorem chunk2_10_0_ok : Covered (grp batch2 10) [127, 229, 231, 237, 239, 245, 247, 253] :=
  run_ok (grp batch2 10) [127, 229, 231, 237, 239, 245, 247, 253] chunk2_10_0 (by decide +kernel)

private def chunk2_10_1 : List Tree := [(.net 9), (.net 4), (.net 5), (.fork 8 2 (.raw 5) (.fork 1 1 (.raw 12) (.fork 5 3 (.fork 1 2 (.raw 12) (.fork 8 3 (.raw 5) (.fork 5 2 (.fork 7 3 (.fork 1 3 (.raw 12) (.fork 0 1 (.fork 7 1 .paid (.raw 5)) (.raw 5))) (.raw 5)) (.raw 5)))) (.net 9)))), (.fork 8 3 (.fork 1 3 (.fork 2 2 (.fork 1 2 (.fork 7 2 (.raw 12) (.fork 8 1 (.raw 11) (.fork 2 1 (.net 11) (.net 4)))) (.net 5)) (.net 5)) (.net 5)) (.net 12)), (.fork 1 3 (.fork 5 3 (.fork 3 2 (.fork 8 3 (.fork 7 2 (.raw 9) (.fork 5 1 (.raw 11) (.fork 3 1 (.net 9) (.net 4)))) (.net 12)) (.net 4)) (.net 5)) (.net 5)), (.fork 8 2 (.fork 0 2 (.net 9) (.net 5)) (.net 4)), (.fork 1 3 (.fork 5 3 (.fork 4 2 (.fork 8 3 (.fork 7 2 (.raw 9) (.fork 5 1 (.raw 11) (.fork 4 1 (.net 9) (.net 4)))) (.net 12)) (.net 4)) (.net 5)) (.net 5)), (.fork 8 2 (.fork 0 2 (.net 9) (.net 5)) (.net 4))]
theorem chunk2_10_1_ok : Covered (grp batch2 10) [255, 319, 383, 419, 423, 427, 431, 435, 439] :=
  run_ok (grp batch2 10) [255, 319, 383, 419, 423, 427, 431, 435, 439] chunk2_10_1 (by decide +kernel)


end Erdos151.Order67.Master.Price125
