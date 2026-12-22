import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk10_0_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk10_0_0_ok : Covered (grp batch10 0) [161, 163, 165, 169, 171, 173, 177, 179, 181, 185, 187, 189, 225, 227, 233, 235, 241, 243, 249, 251, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch10 0) [161, 163, 165, 169, 171, 173, 177, 179, 181, 185, 187, 189, 225, 227, 233, 235, 241, 243, 249, 251, 417, 421, 425, 429, 433, 437, 441, 445] chunk10_0_0 (by decide +kernel)

private def chunk10_1_0 : List Tree := []
theorem chunk10_1_0_ok : Covered (grp batch10 1) [35, 43, 99, 107, 291, 299, 355, 363] :=
  run_ok (grp batch10 1) [35, 43, 99, 107, 291, 299, 355, 363] chunk10_1_0 (by decide +kernel)

private def chunk10_2_0 : List Tree := []
theorem chunk10_2_0_ok : Covered (grp batch10 2) [37, 45, 101, 109, 293, 301, 357, 365] :=
  run_ok (grp batch10 2) [37, 45, 101, 109, 293, 301, 357, 365] chunk10_2_0 (by decide +kernel)

private def chunk10_3_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 3 1 (.net 4) (.net 1)), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 5 2 (.net 6) (.net 1)), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 0 2 (.net 5) (.net 1)), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.net 4), .paid, .paid, .paid]
theorem chunk10_3_0_ok : Covered (grp batch10 3) [39, 47, 55, 63, 103, 111, 119, 127, 163, 165, 167, 171, 173, 175, 179, 181, 183, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 295, 303, 311, 319, 359, 367, 375, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch10 3) [39, 47, 55, 63, 103, 111, 119, 127, 163, 165, 167, 171, 173, 175, 179, 181, 183, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 295, 303, 311, 319, 359, 367, 375, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk10_3_0 (by decide +kernel)

private def chunk10_4_0 : List Tree := [(.raw 1)]
theorem chunk10_4_0_ok : Covered (grp batch10 4) [51, 59, 115, 123, 307, 315, 371, 379] :=
  run_ok (grp batch10 4) [51, 59, 115, 123, 307, 315, 371, 379] chunk10_4_0 (by decide +kernel)

private def chunk10_5_0 : List Tree := [(.raw 1)]
theorem chunk10_5_0_ok : Covered (grp batch10 5) [53, 61, 117, 125, 309, 317, 373, 381] :=
  run_ok (grp batch10 5) [53, 61, 117, 125, 309, 317, 373, 381] chunk10_5_0 (by decide +kernel)

private def chunk10_6_0 : List Tree := []
theorem chunk10_6_0_ok : Covered (grp batch10 6) [161, 169, 177, 185] :=
  run_ok (grp batch10 6) [161, 169, 177, 185] chunk10_6_0 (by decide +kernel)

private def chunk10_7_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 5 1 (.raw 1) (.raw 1)), (.raw 1), (.raw 1), (.fork 2 1 (.raw 1) (.fork 4 1 (.net 4) (.net 4))), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 4 1 (.net 11) (.net 6)), (.net 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 4 1 (.net 11) (.net 5)), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.fork 7 2 (.net 4) (.net 1)), (.net 1), (.net 1), .paid]
theorem chunk10_7_0_ok : Covered (grp batch10 7) [63, 127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 319, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch10 7) [63, 127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 319, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk10_7_0 (by decide +kernel)

private def chunk10_8_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.fork 4 1 (.raw 1) (.net 1)), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 2 2 (.net 9) (.net 1))))), (.fork 8 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 2 2 (.net 9) (.net 1))))), (.fork 6 1 (.net 4) (.net 4)), (.raw 1), (.raw 1), (.fork 8 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 2 2 (.net 9) (.net 1))))), (.fork 8 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 2 2 (.net 9) (.net 1))))), (.fork 7 1 (.net 4) (.net 4)), (.fork 4 1 (.raw 1) (.net 1)), (.raw 1), (.raw 1), (.raw 1), (.fork 3 1 (.net 4) (.net 4)), (.raw 1), (.raw 1)]
theorem chunk10_8_0_ok : Covered (grp batch10 8) [31, 63, 95, 127, 159, 191, 223, 255, 287, 295, 303, 311, 319, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501] :=
  run_ok (grp batch10 8) [31, 63, 95, 127, 159, 191, 223, 255, 287, 295, 303, 311, 319, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501] chunk10_8_0 (by decide +kernel)

private def chunk10_8_1 : List Tree := [(.fork 4 1 (.net 4) (.net 4)), (.raw 1), (.fork 7 1 (.raw 1) (.net 1)), (.fork 7 1 (.raw 1) (.net 1)), (.fork 0 1 (.fork 1 1 (.fork 2 1 (.fork 3 1 (.fork 4 1 (.fork 5 1 (.fork 6 1 (.fork 7 1 (.fork 8 1 (.raw 3) .paid) .paid) .paid) .paid) .paid) .paid) .paid) .paid) .paid)]
theorem chunk10_8_1_ok : Covered (grp batch10 8) [503, 505, 507, 509, 511] :=
  run_ok (grp batch10 8) [503, 505, 507, 509, 511] chunk10_8_1 (by decide +kernel)

private def chunk10_9_0 : List Tree := [(.raw 1)]
theorem chunk10_9_0_ok : Covered (grp batch10 9) [251] :=
  run_ok (grp batch10 9) [251] chunk10_9_0 (by decide +kernel)

private def chunk10_10_0 : List Tree := [(.raw 1)]
theorem chunk10_10_0_ok : Covered (grp batch10 10) [253] :=
  run_ok (grp batch10 10) [253] chunk10_10_0 (by decide +kernel)

private def chunk10_11_0 : List Tree := [(.raw 1)]
theorem chunk10_11_0_ok : Covered (grp batch10 11) [475] :=
  run_ok (grp batch10 11) [475] chunk10_11_0 (by decide +kernel)

private def chunk10_12_0 : List Tree := [(.raw 1)]
theorem chunk10_12_0_ok : Covered (grp batch10 12) [477] :=
  run_ok (grp batch10 12) [477] chunk10_12_0 (by decide +kernel)

private def chunk10_13_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 5 1 (.raw 1) (.net 5)), (.fork 5 1 (.raw 1) (.net 5)), (.net 4), (.raw 1), (.raw 1), (.fork 5 1 (.raw 1) (.net 5)), (.fork 5 1 (.raw 1) (.net 5)), (.net 4), (.raw 1), (.net 6), (.raw 1), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.net 1), (.net 12), .paid]
theorem chunk10_13_0_ok : Covered (grp batch10 13) [31, 63, 95, 127, 159, 191, 223, 255, 287, 295, 303, 311, 319, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch10 13) [31, 63, 95, 127, 159, 191, 223, 255, 287, 295, 303, 311, 319, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk10_13_0 (by decide +kernel)

private def chunk10_14_0 : List Tree := [(.raw 1)]
theorem chunk10_14_0_ok : Covered (grp batch10 14) [221, 253] :=
  run_ok (grp batch10 14) [221, 253] chunk10_14_0 (by decide +kernel)

private def chunk10_15_0 : List Tree := [(.raw 1)]
theorem chunk10_15_0_ok : Covered (grp batch10 15) [271, 335, 399, 461, 463] :=
  run_ok (grp batch10 15) [271, 335, 399, 461, 463] chunk10_15_0 (by decide +kernel)

private def chunk10_16_0 : List Tree := [(.raw 1)]
theorem chunk10_16_0_ok : Covered (grp batch10 16) [279, 343, 407, 469, 471] :=
  run_ok (grp batch10 16) [279, 343, 407, 469, 471] chunk10_16_0 (by decide +kernel)

private def chunk10_17_0 : List Tree := []
theorem chunk10_17_0_ok : Covered (grp batch10 17) [333] :=
  run_ok (grp batch10 17) [333] chunk10_17_0 (by decide +kernel)

private def chunk10_18_0 : List Tree := []
theorem chunk10_18_0_ok : Covered (grp batch10 18) [341] :=
  run_ok (grp batch10 18) [341] chunk10_18_0 (by decide +kernel)

private def chunk10_19_0 : List Tree := [(.raw 1)]
theorem chunk10_19_0_ok : Covered (grp batch10 19) [349, 357, 365, 373, 381] :=
  run_ok (grp batch10 19) [349, 357, 365, 373, 381] chunk10_19_0 (by decide +kernel)

private def chunk10_20_0 : List Tree := []
theorem chunk10_20_0_ok : Covered (grp batch10 20) [397] :=
  run_ok (grp batch10 20) [397] chunk10_20_0 (by decide +kernel)

private def chunk10_21_0 : List Tree := []
theorem chunk10_21_0_ok : Covered (grp batch10 21) [405] :=
  run_ok (grp batch10 21) [405] chunk10_21_0 (by decide +kernel)

private def chunk10_22_0 : List Tree := [(.raw 1)]
theorem chunk10_22_0_ok : Covered (grp batch10 22) [413, 421, 429, 437, 445] :=
  run_ok (grp batch10 22) [413, 421, 429, 437, 445] chunk10_22_0 (by decide +kernel)

private def chunk10_23_0 : List Tree := [(.raw 1)]
theorem chunk10_23_0_ok : Covered (grp batch10 23) [473, 475] :=
  run_ok (grp batch10 23) [473, 475] chunk10_23_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
