import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk6_0_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_0_0_ok : Covered (grp batch6 0) [279, 343, 403, 407, 465, 467, 469, 471] :=
  run_ok (grp batch6 0) [279, 343, 403, 407, 465, 467, 469, 471] chunk6_0_0 (by decide +kernel)

private def chunk6_1_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_1_0_ok : Covered (grp batch6 1) [137, 139, 141, 143, 176, 178, 180, 182, 201, 203, 205, 207, 240, 242, 244, 246, 393, 395, 397, 399, 432, 434, 436, 438, 457, 459, 461, 463, 496, 498, 500, 502] :=
  run_ok (grp batch6 1) [137, 139, 141, 143, 176, 178, 180, 182, 201, 203, 205, 207, 240, 242, 244, 246, 393, 395, 397, 399, 432, 434, 436, 438, 457, 459, 461, 463, 496, 498, 500, 502] chunk6_1_0 (by decide +kernel)

private def chunk6_2_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_2_0_ok : Covered (grp batch6 2) [145, 147, 149, 151, 168, 170, 172, 174, 209, 211, 213, 215, 232, 234, 236, 238, 401, 403, 405, 407, 424, 426, 428, 430, 465, 467, 469, 471, 488, 490, 492, 494] :=
  run_ok (grp batch6 2) [145, 147, 149, 151, 168, 170, 172, 174, 209, 211, 213, 215, 232, 234, 236, 238, 401, 403, 405, 407, 424, 426, 428, 430, 465, 467, 469, 471, 488, 490, 492, 494] chunk6_2_0 (by decide +kernel)

private def chunk6_3_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk6_3_0_ok : Covered (grp batch6 3) [152, 153, 154, 155, 156, 157, 158, 159, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 184, 185, 186, 187, 188, 189, 190, 191, 216, 217, 218, 219, 220, 221, 222, 223, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 248, 249, 250, 251, 252, 253, 254, 255, 408, 409, 410, 411, 412, 413, 414, 415, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 440, 441, 442, 443, 444, 445, 446, 447, 472, 473, 474, 475, 476, 477, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch6 3) [152, 153, 154, 155, 156, 157, 158, 159, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 184, 185, 186, 187, 188, 189, 190, 191, 216, 217, 218, 219, 220, 221, 222, 223, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 248, 249, 250, 251, 252, 253, 254, 255, 408, 409, 410, 411, 412, 413, 414, 415, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 440, 441, 442, 443, 444, 445, 446, 447, 472, 473, 474, 475, 476, 477, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk6_3_0 (by decide +kernel)

private def chunk6_4_0 : List Tree := []
theorem chunk6_4_0_ok : Covered (grp batch6 4) [195, 199, 203, 207, 210, 214, 432, 436, 440, 444] :=
  run_ok (grp batch6 4) [195, 199, 203, 207, 210, 214, 432, 436, 440, 444] chunk6_4_0 (by decide +kernel)

private def chunk6_5_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_5_0_ok : Covered (grp batch6 5) [211, 215, 218, 219, 222, 223, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch6 5) [211, 215, 218, 219, 222, 223, 417, 421, 425, 429, 433, 437, 441, 445] chunk6_5_0 (by decide +kernel)

private def chunk6_6_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk6_6_0_ok : Covered (grp batch6 6) [225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 410, 414, 442, 446] :=
  run_ok (grp batch6 6) [225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 410, 414, 442, 446] chunk6_6_0 (by decide +kernel)

private def chunk6_7_0 : List Tree := [(.raw 1), (.raw 1), (.net 4), (.raw 1), (.fork 2 1 (.net 4) (.net 1)), (.raw 1), (.net 6), (.net 8), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 2 (.net 5) (.net 1)), .paid, (.raw 1), (.raw 1), (.raw 1), (.fork 8 2 (.net 5) (.net 1)), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.fork 7 2 (.net 9) (.net 1)), (.raw 1), .paid, (.raw 1), (.fork 0 1 (.raw 1) (.fork 6 1 (.net 4) (.net 4))), (.raw 1), .paid, (.raw 1), (.fork 7 2 (.net 9) (.net 1)), (.fork 3 1 (.raw 1) (.net 1)), .paid, (.raw 1)]
theorem chunk6_7_0_ok : Covered (grp batch6 7) [229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 403, 407, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 467, 471, 474, 475, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508] :=
  run_ok (grp batch6 7) [229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 403, 407, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 467, 471, 474, 475, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508] chunk6_7_0 (by decide +kernel)

private def chunk6_7_1 : List Tree := [.paid, .paid, .paid]
theorem chunk6_7_1_ok : Covered (grp batch6 7) [509, 510, 511] :=
  run_ok (grp batch6 7) [509, 510, 511] chunk6_7_1 (by decide +kernel)

private def chunk6_8_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_8_0_ok : Covered (grp batch6 8) [236, 238, 488, 490, 492, 494] :=
  run_ok (grp batch6 8) [236, 238, 488, 490, 492, 494] chunk6_8_0 (by decide +kernel)

private def chunk6_9_0 : List Tree := []
theorem chunk6_9_0_ok : Covered (grp batch6 9) [240, 242, 402, 406, 434, 438] :=
  run_ok (grp batch6 9) [240, 242, 402, 406, 434, 438] chunk6_9_0 (by decide +kernel)

private def chunk6_10_0 : List Tree := [(.raw 1)]
theorem chunk6_10_0_ok : Covered (grp batch6 10) [244, 246, 466, 470, 496, 498, 500, 502] :=
  run_ok (grp batch6 10) [244, 246, 466, 470, 496, 498, 500, 502] chunk6_10_0 (by decide +kernel)

private def chunk6_11_0 : List Tree := [(.raw 1)]
theorem chunk6_11_0_ok : Covered (grp batch6 11) [387, 391, 395, 399, 451, 455, 459, 463] :=
  run_ok (grp batch6 11) [387, 391, 395, 399, 451, 455, 459, 463] chunk6_11_0 (by decide +kernel)

private def chunk6_12_0 : List Tree := [(.raw 1)]
theorem chunk6_12_0_ok : Covered (grp batch6 12) [465, 469, 472, 473, 476, 477] :=
  run_ok (grp batch6 12) [465, 469, 472, 473, 476, 477] chunk6_12_0 (by decide +kernel)

private def chunk6_13_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk6_13_0_ok : Covered (grp batch6 13) [110, 236, 238, 283, 299, 315, 346, 347, 362, 363, 366, 378, 379, 488, 490, 492, 494] :=
  run_ok (grp batch6 13) [110, 236, 238, 283, 299, 315, 346, 347, 362, 363, 366, 378, 379, 488, 490, 492, 494] chunk6_13_0 (by decide +kernel)

private def chunk6_14_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.net 1), (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.fork 6 1 (.net 4) (.net 1)), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.net 1), .paid]
theorem chunk6_14_0_ok : Covered (grp batch6 14) [111, 126, 127, 229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 287, 303, 319, 350, 351, 367, 382, 383, 403, 407, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 467, 471, 474, 475, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507] :=
  run_ok (grp batch6 14) [111, 126, 127, 229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 287, 303, 319, 350, 351, 367, 382, 383, 403, 407, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 467, 471, 474, 475, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507] chunk6_14_0 (by decide +kernel)

private def chunk6_14_1 : List Tree := [(.raw 1), .paid, .paid, .paid]
theorem chunk6_14_1_ok : Covered (grp batch6 14) [508, 509, 510, 511] :=
  run_ok (grp batch6 14) [508, 509, 510, 511] chunk6_14_1 (by decide +kernel)

private def chunk6_15_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_15_0_ok : Covered (grp batch6 15) [225, 227, 233, 235, 241, 243, 248, 249, 250, 251] :=
  run_ok (grp batch6 15) [225, 227, 233, 235, 241, 243, 248, 249, 250, 251] chunk6_15_0 (by decide +kernel)

private def chunk6_16_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_16_0_ok : Covered (grp batch6 16) [271, 335, 387, 391, 395, 399, 451, 455, 459, 463] :=
  run_ok (grp batch6 16) [271, 335, 387, 391, 395, 399, 451, 455, 459, 463] chunk6_16_0 (by decide +kernel)

private def chunk6_17_0 : List Tree := []
theorem chunk6_17_0_ok : Covered (grp batch6 17) [105, 107, 240, 242, 297, 301, 432, 434, 436, 438] :=
  run_ok (grp batch6 17) [105, 107, 240, 242, 297, 301, 432, 434, 436, 438] chunk6_17_0 (by decide +kernel)

private def chunk6_18_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_18_0_ok : Covered (grp batch6 18) [109, 111, 244, 246, 299, 303, 361, 363, 365, 367, 496, 498, 500, 502] :=
  run_ok (grp batch6 18) [109, 111, 244, 246, 299, 303, 361, 363, 365, 367, 496, 498, 500, 502] chunk6_18_0 (by decide +kernel)

private def chunk6_19_0 : List Tree := []
theorem chunk6_19_0_ok : Covered (grp batch6 19) [113, 115, 232, 234, 305, 309, 424, 426, 428, 430] :=
  run_ok (grp batch6 19) [113, 115, 232, 234, 305, 309, 424, 426, 428, 430] chunk6_19_0 (by decide +kernel)

private def chunk6_20_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk6_20_0_ok : Covered (grp batch6 20) [117, 119, 236, 238, 307, 311, 369, 371, 373, 375, 488, 490, 492, 494] :=
  run_ok (grp batch6 20) [117, 119, 236, 238, 307, 311, 369, 371, 373, 375, 488, 490, 492, 494] chunk6_20_0 (by decide +kernel)

private def chunk6_21_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1)]
theorem chunk6_21_0_ok : Covered (grp batch6 21) [120, 121, 122, 123, 225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 312, 313, 314, 316, 317, 318, 417, 421, 425, 429, 433, 437, 440, 441, 442, 444, 445, 446] :=
  run_ok (grp batch6 21) [120, 121, 122, 123, 225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 312, 313, 314, 316, 317, 318, 417, 421, 425, 429, 433, 437, 440, 441, 442, 444, 445, 446] chunk6_21_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
