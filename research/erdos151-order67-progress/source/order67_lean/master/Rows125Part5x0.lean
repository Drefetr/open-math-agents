import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk5_0_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1)]
theorem chunk5_0_0_ok : Covered (grp batch5 0) [225, 227, 233, 235, 240, 241, 242, 243, 248, 249, 250, 251, 316, 317, 318, 417, 421, 425, 429, 432, 433, 434, 436, 437, 438, 440, 441, 442, 444, 445, 446] :=
  run_ok (grp batch5 0) [225, 227, 233, 235, 240, 241, 242, 243, 248, 249, 250, 251, 316, 317, 318, 417, 421, 425, 429, 432, 433, 434, 436, 437, 438, 440, 441, 442, 444, 445, 446] chunk5_0_0 (by decide +kernel)

private def chunk5_1_0 : List Tree := []
theorem chunk5_1_0_ok : Covered (grp batch5 1) [98, 99, 106, 107, 114, 115, 122, 123, 290, 294, 298, 306, 310, 314, 416, 420, 424, 428, 432, 436, 440, 444] :=
  run_ok (grp batch5 1) [98, 99, 106, 107, 114, 115, 122, 123, 290, 294, 298, 306, 310, 314, 416, 420, 424, 428, 432, 436, 440, 444] chunk5_1_0 (by decide +kernel)

private def chunk5_2_0 : List Tree := [(.raw 1)]
theorem chunk5_2_0_ok : Covered (grp batch5 2) [102, 103, 118, 119, 291, 295, 307, 311, 354, 355, 358, 359, 370, 371, 374, 375] :=
  run_ok (grp batch5 2) [102, 103, 118, 119, 291, 295, 307, 311, 354, 355, 358, 359, 370, 371, 374, 375] chunk5_2_0 (by decide +kernel)

private def chunk5_3_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 9), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.fork 4 1 (.raw 1) (.net 1))]
theorem chunk5_3_0_ok : Covered (grp batch5 3) [110, 111, 126, 127, 228, 229, 230, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255, 299, 303, 315, 319, 362, 363, 366, 367, 378, 379, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506] :=
  run_ok (grp batch5 3) [110, 111, 126, 127, 228, 229, 230, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255, 299, 303, 315, 319, 362, 363, 366, 367, 378, 379, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506] chunk5_3_0 (by decide +kernel)

private def chunk5_3_1 : List Tree := [.paid, (.raw 1), .paid, .paid, .paid]
theorem chunk5_3_1_ok : Covered (grp batch5 3) [507, 508, 509, 510, 511] :=
  run_ok (grp batch5 3) [507, 508, 509, 510, 511] chunk5_3_1 (by decide +kernel)

private def chunk5_4_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk5_4_0_ok : Covered (grp batch5 4) [224, 225, 226, 227, 232, 233, 234, 235, 240, 241, 242, 243, 248, 249, 250, 251, 302, 318, 418, 422, 426, 430, 434, 438, 442, 446] :=
  run_ok (grp batch5 4) [224, 225, 226, 227, 232, 233, 234, 235, 240, 241, 242, 243, 248, 249, 250, 251, 302, 318, 418, 422, 426, 430, 434, 438, 442, 446] chunk5_4_0 (by decide +kernel)

private def chunk5_5_0 : List Tree := [(.raw 1)]
theorem chunk5_5_0_ok : Covered (grp batch5 5) [417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch5 5) [417, 421, 425, 429, 433, 437, 441, 445] chunk5_5_0 (by decide +kernel)

private def chunk5_6_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk5_6_0_ok : Covered (grp batch5 6) [160, 161, 162, 164, 165, 166, 168, 169, 170, 172, 173, 174, 176, 177, 180, 181, 184, 185, 188, 189, 224, 226, 228, 230, 232, 234, 236, 238, 416, 417, 418, 420, 421, 422, 424, 425, 426, 428, 429, 430, 432, 433, 436, 437, 440, 441, 444, 445, 480, 482, 484, 486, 488, 490, 492, 494] :=
  run_ok (grp batch5 6) [160, 161, 162, 164, 165, 166, 168, 169, 170, 172, 173, 174, 176, 177, 180, 181, 184, 185, 188, 189, 224, 226, 228, 230, 232, 234, 236, 238, 416, 417, 418, 420, 421, 422, 424, 425, 426, 428, 429, 430, 432, 433, 436, 437, 440, 441, 444, 445, 480, 482, 484, 486, 488, 490, 492, 494] chunk5_6_0 (by decide +kernel)

private def chunk5_7_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 5), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 8), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 5), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.net 8), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk5_7_0_ok : Covered (grp batch5 7) [163, 167, 171, 175, 178, 179, 182, 183, 186, 187, 190, 191, 225, 227, 229, 231, 233, 235, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 419, 423, 427, 431, 434, 435, 438, 439, 442, 443, 446, 447, 481, 483, 485, 487, 489, 491, 493, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch5 7) [163, 167, 171, 175, 178, 179, 182, 183, 186, 187, 190, 191, 225, 227, 229, 231, 233, 235, 237, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 419, 423, 427, 431, 434, 435, 438, 439, 442, 443, 446, 447, 481, 483, 485, 487, 489, 491, 493, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk5_7_0 (by decide +kernel)

private def chunk5_8_0 : List Tree := []
theorem chunk5_8_0_ok : Covered (grp batch5 8) [201, 203, 240, 242, 393, 397, 432, 436] :=
  run_ok (grp batch5 8) [201, 203, 240, 242, 393, 397, 432, 436] chunk5_8_0 (by decide +kernel)

private def chunk5_9_0 : List Tree := []
theorem chunk5_9_0_ok : Covered (grp batch5 9) [205, 207] :=
  run_ok (grp batch5 9) [205, 207] chunk5_9_0 (by decide +kernel)

private def chunk5_10_0 : List Tree := []
theorem chunk5_10_0_ok : Covered (grp batch5 10) [209, 211, 232, 234, 401, 405, 424, 428] :=
  run_ok (grp batch5 10) [209, 211, 232, 234, 401, 405, 424, 428] chunk5_10_0 (by decide +kernel)

private def chunk5_11_0 : List Tree := []
theorem chunk5_11_0_ok : Covered (grp batch5 11) [213, 215] :=
  run_ok (grp batch5 11) [213, 215] chunk5_11_0 (by decide +kernel)

private def chunk5_12_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk5_12_0_ok : Covered (grp batch5 12) [216, 217, 218, 219, 220, 221, 222, 223, 225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 408, 409, 410, 412, 413, 414, 417, 421, 425, 429, 433, 437, 440, 441, 442, 444, 445, 446] :=
  run_ok (grp batch5 12) [216, 217, 218, 219, 220, 221, 222, 223, 225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 408, 409, 410, 412, 413, 414, 417, 421, 425, 429, 433, 437, 440, 441, 442, 444, 445, 446] chunk5_12_0 (by decide +kernel)

private def chunk5_13_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 2 1 (.raw 1) (.net 1)), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 1 1 (.raw 1) (.net 1)), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.fork 8 1 (.raw 1) (.fork 5 1 (.net 10) (.net 1))), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk5_13_0_ok : Covered (grp batch5 13) [229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 472, 473, 474, 475, 476, 477, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch5 13) [229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 472, 473, 474, 475, 476, 477, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk5_13_0 (by decide +kernel)

private def chunk5_14_0 : List Tree := [(.raw 1)]
theorem chunk5_14_0_ok : Covered (grp batch5 14) [236, 238, 488, 490, 492, 494] :=
  run_ok (grp batch5 14) [236, 238, 488, 490, 492, 494] chunk5_14_0 (by decide +kernel)

private def chunk5_15_0 : List Tree := [(.raw 1)]
theorem chunk5_15_0_ok : Covered (grp batch5 15) [244, 246, 496, 498, 500, 502] :=
  run_ok (grp batch5 15) [244, 246, 496, 498, 500, 502] chunk5_15_0 (by decide +kernel)

private def chunk5_16_0 : List Tree := [(.raw 1)]
theorem chunk5_16_0_ok : Covered (grp batch5 16) [395, 399, 457, 459, 461, 463] :=
  run_ok (grp batch5 16) [395, 399, 457, 459, 461, 463] chunk5_16_0 (by decide +kernel)

private def chunk5_17_0 : List Tree := [(.raw 1)]
theorem chunk5_17_0_ok : Covered (grp batch5 17) [403, 407, 465, 467, 469, 471] :=
  run_ok (grp batch5 17) [403, 407, 465, 467, 469, 471] chunk5_17_0 (by decide +kernel)

private def chunk5_18_0 : List Tree := []
theorem chunk5_18_0_ok : Covered (grp batch5 18) [426, 430] :=
  run_ok (grp batch5 18) [426, 430] chunk5_18_0 (by decide +kernel)

private def chunk5_19_0 : List Tree := []
theorem chunk5_19_0_ok : Covered (grp batch5 19) [434, 438] :=
  run_ok (grp batch5 19) [434, 438] chunk5_19_0 (by decide +kernel)

private def chunk5_20_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk5_20_0_ok : Covered (grp batch5 20) [118, 244, 246, 374, 496, 498, 500, 502] :=
  run_ok (grp batch5 20) [118, 244, 246, 374, 496, 498, 500, 502] chunk5_20_0 (by decide +kernel)

private def chunk5_21_0 : List Tree := [(.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.net 1), (.raw 1), (.net 1), (.net 4), (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.fork 5 1 (.net 10) (.net 1)), (.raw 1), .paid]
theorem chunk5_21_0_ok : Covered (grp batch5 21) [119, 126, 127, 229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 287, 311, 319, 350, 351, 375, 382, 383, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 472, 473, 474, 475, 476, 477, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507] :=
  run_ok (grp batch5 21) [119, 126, 127, 229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 287, 311, 319, 350, 351, 375, 382, 383, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 472, 473, 474, 475, 476, 477, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507] chunk5_21_0 (by decide +kernel)

private def chunk5_21_1 : List Tree := [(.raw 1), .paid, .paid, .paid]
theorem chunk5_21_1_ok : Covered (grp batch5 21) [508, 509, 510, 511] :=
  run_ok (grp batch5 21) [508, 509, 510, 511] chunk5_21_1 (by decide +kernel)


end Erdos151.Order67.Master.Price125
