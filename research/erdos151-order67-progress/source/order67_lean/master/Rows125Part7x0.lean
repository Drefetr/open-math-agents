import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk7_0_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk7_0_0_ok : Covered (grp batch7 0) [124, 125, 126, 127, 229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 315, 319, 376, 377, 378, 379, 380, 381, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch7 0) [124, 125, 126, 127, 229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 315, 319, 376, 377, 378, 379, 380, 381, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk7_0_0 (by decide +kernel)

private def chunk7_1_0 : List Tree := [(.raw 1)]
theorem chunk7_1_0_ok : Covered (grp batch7 1) [97, 99, 105, 107, 112, 114, 240, 242, 289, 293, 297, 301, 304, 306, 308, 310, 312, 314, 316, 318, 432, 434, 436, 438, 440, 442, 444, 446] :=
  run_ok (grp batch7 1) [97, 99, 105, 107, 112, 114, 240, 242, 289, 293, 297, 301, 304, 306, 308, 310, 312, 314, 316, 318, 432, 434, 436, 438, 440, 442, 444, 446] chunk7_1_0 (by decide +kernel)

private def chunk7_2_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk7_2_0_ok : Covered (grp batch7 2) [101, 103, 109, 111, 116, 118, 244, 246, 291, 295, 299, 303, 353, 355, 357, 359, 361, 363, 365, 367, 368, 370, 372, 374, 496, 498, 500, 502] :=
  run_ok (grp batch7 2) [101, 103, 109, 111, 116, 118, 244, 246, 291, 295, 299, 303, 353, 355, 357, 359, 361, 363, 365, 367, 368, 370, 372, 374, 496, 498, 500, 502] chunk7_2_0 (by decide +kernel)

private def chunk7_3_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk7_3_0_ok : Covered (grp batch7 3) [113, 115, 120, 121, 122, 123, 225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 305, 309, 313, 317, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch7 3) [113, 115, 120, 121, 122, 123, 225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 305, 309, 313, 317, 417, 421, 425, 429, 433, 437, 441, 445] chunk7_3_0 (by decide +kernel)

private def chunk7_4_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk7_4_0_ok : Covered (grp batch7 4) [117, 119, 124, 125, 126, 127, 229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 307, 311, 315, 319, 369, 371, 373, 375, 376, 377, 378, 379, 380, 381, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch7 4) [117, 119, 124, 125, 126, 127, 229, 231, 237, 239, 245, 247, 252, 253, 254, 255, 307, 311, 315, 319, 369, 371, 373, 375, 376, 377, 378, 379, 380, 381, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk7_4_0 (by decide +kernel)

private def chunk7_5_0 : List Tree := []
theorem chunk7_5_0_ok : Covered (grp batch7 5) [99, 107, 114, 306, 314, 432, 436, 440, 444] :=
  run_ok (grp batch7 5) [99, 107, 114, 306, 314, 432, 436, 440, 444] chunk7_5_0 (by decide +kernel)

private def chunk7_6_0 : List Tree := [(.raw 1)]
theorem chunk7_6_0_ok : Covered (grp batch7 6) [103, 111, 291, 295, 299, 303, 355, 359, 363, 367] :=
  run_ok (grp batch7 6) [103, 111, 291, 295, 299, 303, 355, 359, 363, 367] chunk7_6_0 (by decide +kernel)

private def chunk7_7_0 : List Tree := []
theorem chunk7_7_0_ok : Covered (grp batch7 7) [115, 122, 123] :=
  run_ok (grp batch7 7) [115, 122, 123] chunk7_7_0 (by decide +kernel)

private def chunk7_8_0 : List Tree := [(.raw 1), (.fork 0 1 (.raw 1) (.fork 6 1 (.net 6) (.net 4))), (.fork 3 1 (.raw 1) (.net 7)), (.net 5), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.raw 1), (.fork 5 2 (.net 4) (.net 1)), (.raw 1), (.net 9), (.net 7), .paid, (.raw 1), (.raw 1), (.fork 8 2 (.net 4) (.net 1)), (.net 4), (.raw 1), (.fork 4 1 (.net 4) (.net 5)), (.raw 1), (.net 4), (.net 5), (.net 5), (.net 5), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 2 (.net 5) (.net 1)), .paid, (.raw 1), (.raw 1), (.raw 1), (.fork 7 2 (.net 9) (.net 1)), (.raw 1), .paid]
theorem chunk7_8_0_ok : Covered (grp batch7 8) [118, 119, 126, 127, 229, 231, 237, 239, 244, 245, 246, 247, 252, 253, 254, 255, 307, 311, 315, 319, 370, 371, 374, 375, 378, 379, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 496] :=
  run_ok (grp batch7 8) [118, 119, 126, 127, 229, 231, 237, 239, 244, 245, 246, 247, 252, 253, 254, 255, 307, 311, 315, 319, 370, 371, 374, 375, 378, 379, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 496] chunk7_8_0 (by decide +kernel)

private def chunk7_8_1 : List Tree := [(.raw 1), (.raw 1), (.fork 6 1 (.net 4) (.net 4)), (.raw 1), (.raw 1), .paid, (.raw 1), (.fork 7 2 (.net 9) (.net 1)), (.fork 3 1 (.raw 1) (.net 1)), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk7_8_1_ok : Covered (grp batch7 8) [497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch7 8) [497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk7_8_1 (by decide +kernel)

private def chunk7_9_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk7_9_0_ok : Covered (grp batch7 9) [225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 318, 442, 446] :=
  run_ok (grp batch7 9) [225, 227, 233, 235, 241, 243, 248, 249, 250, 251, 318, 442, 446] chunk7_9_0 (by decide +kernel)

private def chunk7_10_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk7_10_0_ok : Covered (grp batch7 10) [228, 230, 236, 238, 480, 482, 484, 486, 488, 490, 492, 494] :=
  run_ok (grp batch7 10) [228, 230, 236, 238, 480, 482, 484, 486, 488, 490, 492, 494] chunk7_10_0 (by decide +kernel)

private def chunk7_11_0 : List Tree := []
theorem chunk7_11_0_ok : Covered (grp batch7 11) [240, 242, 310, 434, 438] :=
  run_ok (grp batch7 11) [240, 242, 310, 434, 438] chunk7_11_0 (by decide +kernel)

private def chunk7_12_0 : List Tree := [(.raw 1)]
theorem chunk7_12_0_ok : Covered (grp batch7 12) [417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch7 12) [417, 421, 425, 429, 433, 437, 441, 445] chunk7_12_0 (by decide +kernel)

private def chunk7_13_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.net 5), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.net 4), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.net 4), (.raw 1), .paid, (.raw 1), (.net 4), .paid, .paid, (.net 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 4), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.raw 1), .paid]
theorem chunk7_13_0_ok : Covered (grp batch7 13) [102, 103, 110, 111, 118, 119, 126, 127, 228, 229, 230, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255, 291, 295, 299, 303, 307, 311, 315, 319, 354, 355, 358, 359, 362, 363, 366, 367, 370, 371, 374, 375, 378, 379, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496] :=
  run_ok (grp batch7 13) [102, 103, 110, 111, 118, 119, 126, 127, 228, 229, 230, 231, 236, 237, 238, 239, 244, 245, 246, 247, 252, 253, 254, 255, 291, 295, 299, 303, 307, 311, 315, 319, 354, 355, 358, 359, 362, 363, 366, 367, 370, 371, 374, 375, 378, 379, 382, 383, 419, 423, 427, 431, 435, 439, 443, 447, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496] chunk7_13_0 (by decide +kernel)

private def chunk7_13_1 : List Tree := [(.raw 1), (.raw 1), (.net 4), (.raw 1), (.raw 1), .paid, (.raw 1), (.net 9), (.net 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk7_13_1_ok : Covered (grp batch7 13) [497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] :=
  run_ok (grp batch7 13) [497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511] chunk7_13_1 (by decide +kernel)


end Erdos151.Order67.Master.Price125
