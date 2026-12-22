import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk9_0_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk9_0_0_ok : Covered (grp batch9 0) [113, 115, 121, 123, 225, 227, 233, 235, 241, 243, 249, 251, 293, 301, 305, 309, 313, 317, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch9 0) [113, 115, 121, 123, 225, 227, 233, 235, 241, 243, 249, 251, 293, 301, 305, 309, 313, 317, 417, 421, 425, 429, 433, 437, 441, 445] chunk9_0_0 (by decide +kernel)

private def chunk9_1_0 : List Tree := []
theorem chunk9_1_0_ok : Covered (grp batch9 1) [291, 299, 353, 355, 361, 363] :=
  run_ok (grp batch9 1) [291, 299, 353, 355, 361, 363] chunk9_1_0 (by decide +kernel)

private def chunk9_2_0 : List Tree := []
theorem chunk9_2_0_ok : Covered (grp batch9 2) [33, 35, 41, 43, 97, 99, 105, 107, 289, 291, 297, 299, 353, 355, 361, 363] :=
  run_ok (grp batch9 2) [33, 35, 41, 43, 97, 99, 105, 107, 289, 291, 297, 299, 353, 355, 361, 363] chunk9_2_0 (by decide +kernel)

private def chunk9_3_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk9_3_0_ok : Covered (grp batch9 3) [37, 39, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 101, 103, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 293, 295, 301, 303, 305, 307, 309, 311, 313, 315, 317, 319, 357, 359, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch9 3) [37, 39, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 101, 103, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 293, 295, 301, 303, 305, 307, 309, 311, 313, 315, 317, 319, 357, 359, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk9_3_0 (by decide +kernel)

private def chunk9_4_0 : List Tree := []
theorem chunk9_4_0_ok : Covered (grp batch9 4) [41, 43, 105, 107, 297, 299, 361, 363] :=
  run_ok (grp batch9 4) [41, 43, 105, 107, 297, 299, 361, 363] chunk9_4_0 (by decide +kernel)

private def chunk9_5_0 : List Tree := [(.raw 1)]
theorem chunk9_5_0_ok : Covered (grp batch9 5) [45, 47, 109, 111, 301, 303, 365, 367] :=
  run_ok (grp batch9 5) [45, 47, 109, 111, 301, 303, 365, 367] chunk9_5_0 (by decide +kernel)

private def chunk9_6_0 : List Tree := []
theorem chunk9_6_0_ok : Covered (grp batch9 6) [49, 51, 113, 115, 305, 307, 369, 371] :=
  run_ok (grp batch9 6) [49, 51, 113, 115, 305, 307, 369, 371] chunk9_6_0 (by decide +kernel)

private def chunk9_7_0 : List Tree := [(.raw 1)]
theorem chunk9_7_0_ok : Covered (grp batch9 7) [53, 55, 117, 119, 309, 311, 373, 375] :=
  run_ok (grp batch9 7) [53, 55, 117, 119, 309, 311, 373, 375] chunk9_7_0 (by decide +kernel)

private def chunk9_8_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk9_8_0_ok : Covered (grp batch9 8) [57, 59, 61, 63, 121, 123, 125, 127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 313, 315, 317, 319, 377, 379, 381, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch9 8) [57, 59, 61, 63, 121, 123, 125, 127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 313, 315, 317, 319, 377, 379, 381, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk9_8_0 (by decide +kernel)

private def chunk9_9_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk9_9_0_ok : Covered (grp batch9 9) [55, 63, 167, 175, 183, 191] :=
  run_ok (grp batch9 9) [55, 63, 167, 175, 183, 191] chunk9_9_0 (by decide +kernel)

private def chunk9_10_0 : List Tree := []
theorem chunk9_10_0_ok : Covered (grp batch9 10) [99, 107] :=
  run_ok (grp batch9 10) [99, 107] chunk9_10_0 (by decide +kernel)

private def chunk9_11_0 : List Tree := []
theorem chunk9_11_0_ok : Covered (grp batch9 11) [101, 109, 357, 365] :=
  run_ok (grp batch9 11) [101, 109, 357, 365] chunk9_11_0 (by decide +kernel)

private def chunk9_12_0 : List Tree := [(.fork 6 3 (.fork 1 3 (.fork 2 3 (.fork 1 1 (.raw 4) (.fork 0 2 (.raw 5) (.fork 6 2 (.fork 2 2 (.raw 5) (.fork 5 3 (.raw 4) (.fork 1 2 (.raw 4) (.net 5)))) (.fork 2 2 (.fork 1 2 (.raw 10) (.net 10)) (.net 4))))) (.fork 0 3 (.fork 1 1 (.raw 6) (.fork 6 2 (.fork 5 3 (.raw 6) (.raw 5)) (.fork 0 2 (.raw 5) (.net 4)))) (.fork 1 1 (.raw 4) (.fork 5 3 (.net 4) (.net 4))))) (.fork 0 2 (.raw 5) (.fork 6 2 (.fork 2 2 (.raw 5) (.fork 0 3 (.raw 5) (.net 4))) (.net 5)))) (.fork 1 3 (.fork 2 3 (.fork 1 2 (.fork 0 3 (.raw 10) (.fork 2 2 (.raw 10) (.net 4))) (.fork 5 3 (.net 10) (.net 5))) (.net 10)) (.net 5)))]
theorem chunk9_12_0_ok : Covered (grp batch9 12) [103] :=
  run_ok (grp batch9 12) [103] chunk9_12_0 (by decide +kernel)

private def chunk9_12_1 : List Tree := [(.fork 3 3 (.fork 6 3 (.fork 1 3 (.fork 3 2 (.fork 0 3 (.fork 2 3 (.fork 6 2 (.fork 5 2 (.raw 4) (.fork 0 1 (.raw 9) (.fork 1 2 (.fork 3 1 (.raw 4) (.fork 0 2 (.raw 9) (.net 9))) (.fork 3 1 (.net 5) (.net 5))))) (.fork 1 2 (.fork 0 1 (.raw 9) (.fork 5 2 (.raw 4) (.fork 1 1 (.net 4) (.net 4)))) (.net 5))) (.fork 0 2 (.fork 6 2 (.fork 5 2 (.raw 6) (.net 9)) (.net 4)) (.net 4))) (.fork 5 1 (.net 4) (.fork 2 3 (.fork 6 2 (.fork 5 2 (.raw 4) (.fork 3 1 (.net 4) .paid)) (.net 4)) .paid))) (.fork 5 3 (.fork 0 2 (.fork 6 2 (.fork 1 2 (.fork 5 2 (.fork 2 2 (.fork 1 1 (.fork 0 1 (.fork 2 1 (.fork 5 1 .paid .paid) (.fork 5 1 .paid .paid)) (.fork 2 1 (.fork 5 1 .paid .paid) (.fork 5 1 (.fork 6 1 .paid (.raw 4)) (.raw 4)))) (.fork 0 1 (.fork 2 1 (.fork 5 1 .paid (.fork 6 1 .paid (.raw 4))) (.fork 5 1 .paid (.raw 4))) (.fork 2 1 (.fork 5 1 .paid (.raw 4)) (.raw 4)))) (.fork 0 1 (.fork 5 1 .paid (.raw 6)) (.raw 6))) (.fork 1 1 (.fork 0 1 .paid (.raw 6)) (.raw 6))) (.fork 5 1 .paid .paid)) (.fork 5 1 .paid .paid)) (.fork 5 1 .paid .paid)) .paid)) (.fork 2 1 (.net 5) (.net 5))) (.fork 1 1 (.net 10) (.net 10))) (.fork 1 1 (.fork 0 1 .paid .paid) (.fork 0 1 .paid .paid)))]
theorem chunk9_12_1_ok : Covered (grp batch9 12) [111] :=
  run_ok (grp batch9 12) [111] chunk9_12_1 (by decide +kernel)

private def chunk9_12_2 : List Tree := [(.fork 4 3 (.fork 0 3 (.fork 6 3 (.fork 4 1 (.raw 6) (.fork 2 2 (.raw 8) (.fork 0 2 (.fork 5 3 (.raw 6) (.raw 8)) (.fork 6 2 (.raw 8) (.net 4))))) (.fork 4 1 (.raw 10) (.fork 0 2 (.fork 5 3 (.raw 10) (.fork 2 3 (.raw 8) (.net 6))) (.fork 2 2 (.raw 8) (.net 4))))) (.fork 6 3 (.fork 4 2 (.raw 4) (.fork 5 3 (.raw 4) (.net 8))) (.net 4))) (.fork 0 3 (.fork 6 2 (.raw 8) (.fork 2 2 (.raw 8) (.fork 6 3 (.net 8) (.net 8)))) (.net 4))), (.fork 6 3 (.fork 4 3 (.fork 1 3 (.fork 0 3 (.fork 2 3 (.fork 6 2 (.fork 5 2 (.raw 4) (.fork 4 1 (.raw 5) (.net 4))) (.net 4)) (.net 6)) (.net 4)) (.net 5)) (.net 8)) (.net 10))]
theorem chunk9_12_2_ok : Covered (grp batch9 12) [117, 119] :=
  run_ok (grp batch9 12) [117, 119] chunk9_12_2 (by decide +kernel)


end Erdos151.Order67.Master.Price125
