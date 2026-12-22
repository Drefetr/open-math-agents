import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk8_16_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.fork 5 1 (.raw 1) (.fork 8 1 (.net 4) (.net 1))), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk8_16_0_ok : Covered (grp batch8 16) [229, 231, 237, 239, 244, 245, 246, 247, 252, 253, 254, 255, 395, 399, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 459, 463, 475, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 500, 501, 502, 503, 505, 507, 508, 509, 510, 511] :=
  run_ok (grp batch8 16) [229, 231, 237, 239, 244, 245, 246, 247, 252, 253, 254, 255, 395, 399, 411, 415, 419, 423, 427, 431, 435, 439, 443, 447, 459, 463, 475, 478, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 500, 501, 502, 503, 505, 507, 508, 509, 510, 511] chunk8_16_0 (by decide +kernel)

private def chunk8_17_0 : List Tree := [(.raw 1)]
theorem chunk8_17_0_ok : Covered (grp batch8 17) [387, 391, 403, 407, 451, 455, 467, 470, 471] :=
  run_ok (grp batch8 17) [387, 391, 403, 407, 451, 455, 467, 470, 471] chunk8_17_0 (by decide +kernel)

private def chunk8_18_0 : List Tree := []
theorem chunk8_18_0_ok : Covered (grp batch8 18) [454] :=
  run_ok (grp batch8 18) [454] chunk8_18_0 (by decide +kernel)

private def chunk8_19_0 : List Tree := []
theorem chunk8_19_0_ok : Covered (grp batch8 19) [105, 107, 297] :=
  run_ok (grp batch8 19) [105, 107, 297] chunk8_19_0 (by decide +kernel)

private def chunk8_20_0 : List Tree := [(.raw 1)]
theorem chunk8_20_0_ok : Covered (grp batch8 20) [109, 111, 303, 365, 367] :=
  run_ok (grp batch8 20) [109, 111, 303, 365, 367] chunk8_20_0 (by decide +kernel)

private def chunk8_21_0 : List Tree := []
theorem chunk8_21_0_ok : Covered (grp batch8 21) [113, 115, 305] :=
  run_ok (grp batch8 21) [113, 115, 305] chunk8_21_0 (by decide +kernel)

private def chunk8_22_0 : List Tree := [(.raw 1)]
theorem chunk8_22_0_ok : Covered (grp batch8 22) [117, 119, 311, 373, 375] :=
  run_ok (grp batch8 22) [117, 119, 311, 373, 375] chunk8_22_0 (by decide +kernel)

private def chunk8_23_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk8_23_0_ok : Covered (grp batch8 23) [121, 123, 225, 227, 233, 235, 241, 243, 249, 251, 313, 317, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch8 23) [121, 123, 225, 227, 233, 235, 241, 243, 249, 251, 313, 317, 417, 421, 425, 429, 433, 437, 441, 445] chunk8_23_0 (by decide +kernel)

private def chunk8_24_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 1 (.net 4) (.net 4)), (.net 1), (.raw 1), (.raw 1), (.fork 8 1 (.net 4) (.net 4)), (.net 1), (.raw 1), (.net 1), (.net 1), .paid]
theorem chunk8_24_0_ok : Covered (grp batch8 24) [125, 127, 229, 231, 237, 239, 245, 247, 253, 255, 315, 319, 377, 379, 381, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch8 24) [125, 127, 229, 231, 237, 239, 245, 247, 253, 255, 315, 319, 377, 379, 381, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk8_24_0 (by decide +kernel)

private def chunk8_25_0 : List Tree := []
theorem chunk8_25_0_ok : Covered (grp batch8 25) [299, 361, 363] :=
  run_ok (grp batch8 25) [299, 361, 363] chunk8_25_0 (by decide +kernel)

private def chunk8_26_0 : List Tree := []
theorem chunk8_26_0_ok : Covered (grp batch8 26) [301] :=
  run_ok (grp batch8 26) [301] chunk8_26_0 (by decide +kernel)

private def chunk8_27_0 : List Tree := []
theorem chunk8_27_0_ok : Covered (grp batch8 27) [307, 369, 371] :=
  run_ok (grp batch8 27) [307, 369, 371] chunk8_27_0 (by decide +kernel)

private def chunk8_28_0 : List Tree := []
theorem chunk8_28_0_ok : Covered (grp batch8 28) [309] :=
  run_ok (grp batch8 28) [309] chunk8_28_0 (by decide +kernel)

private def chunk8_29_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk8_29_0_ok : Covered (grp batch8 29) [121, 123, 225, 227, 233, 235, 241, 243, 249, 251, 313, 317, 417, 421, 425, 429, 433, 437, 441, 445] :=
  run_ok (grp batch8 29) [121, 123, 225, 227, 233, 235, 241, 243, 249, 251, 313, 317, 417, 421, 425, 429, 433, 437, 441, 445] chunk8_29_0 (by decide +kernel)

private def chunk8_30_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk8_30_0_ok : Covered (grp batch8 30) [125, 127, 229, 231, 237, 239, 245, 247, 253, 255, 315, 319, 377, 379, 381, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch8 30) [125, 127, 229, 231, 237, 239, 245, 247, 253, 255, 315, 319, 377, 379, 381, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk8_30_0 (by decide +kernel)

private def chunk8_31_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk8_31_0_ok : Covered (grp batch8 31) [57, 59, 61, 63, 121, 123, 125, 127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 313, 315, 317, 319, 377, 379, 381, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch8 31) [57, 59, 61, 63, 121, 123, 125, 127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185, 187, 189, 191, 225, 227, 229, 231, 233, 235, 237, 239, 241, 243, 245, 247, 249, 251, 253, 255, 313, 315, 317, 319, 377, 379, 381, 383, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk8_31_0 (by decide +kernel)

private def chunk8_32_0 : List Tree := []
theorem chunk8_32_0_ok : Covered (grp batch8 32) [97, 99, 105, 107, 289, 297] :=
  run_ok (grp batch8 32) [97, 99, 105, 107, 289, 297] chunk8_32_0 (by decide +kernel)

private def chunk8_33_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.fork 5 2 (.net 4) (.net 4)), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk8_33_0_ok : Covered (grp batch8 33) [101, 103, 109, 111, 117, 119, 125, 127, 229, 231, 237, 239, 245, 247, 253, 255, 295, 303, 307, 311, 315, 319, 357, 359, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch8 33) [101, 103, 109, 111, 117, 119, 125, 127, 229, 231, 237, 239, 245, 247, 253, 255, 295, 303, 307, 311, 315, 319, 357, 359, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 419, 423, 427, 431, 435, 439, 443, 447, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk8_33_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
