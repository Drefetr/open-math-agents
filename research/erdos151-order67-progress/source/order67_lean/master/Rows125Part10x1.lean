import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk10_24_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.net 1), (.net 1), .paid]
theorem chunk10_24_0_ok : Covered (grp batch10 24) [287, 295, 303, 311, 319, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch10 24) [287, 295, 303, 311, 319, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk10_24_0 (by decide +kernel)

private def chunk10_25_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk10_25_0_ok : Covered (grp batch10 25) [347, 355, 363, 371, 379, 413, 421, 429, 437, 445] :=
  run_ok (grp batch10 25) [347, 355, 363, 371, 379, 413, 421, 429, 437, 445] chunk10_25_0 (by decide +kernel)

private def chunk10_26_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk10_26_0_ok : Covered (grp batch10 26) [349, 357, 365, 373, 381, 411, 419, 427, 435, 443] :=
  run_ok (grp batch10 26) [349, 357, 365, 373, 381, 411, 419, 427, 435, 443] chunk10_26_0 (by decide +kernel)

private def chunk10_27_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 0 2 (.net 6) (.net 5)), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 0 2 (.net 6) (.net 5)), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 4), (.raw 1), .paid, (.net 1), .paid]
theorem chunk10_27_0_ok : Covered (grp batch10 27) [263, 271, 279, 287, 295, 303, 311, 319, 327, 335, 343, 351, 359, 367, 375, 383, 391, 399, 407, 415, 423, 431, 439, 447, 453, 455, 461, 463, 469, 471, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch10 27) [263, 271, 279, 287, 295, 303, 311, 319, 327, 335, 343, 351, 359, 367, 375, 383, 391, 399, 407, 415, 423, 431, 439, 447, 453, 455, 461, 463, 469, 471, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk10_27_0 (by decide +kernel)

private def chunk10_28_0 : List Tree := [(.raw 1)]
theorem chunk10_28_0_ok : Covered (grp batch10 28) [325, 333, 341, 349, 357, 365, 373, 381] :=
  run_ok (grp batch10 28) [325, 333, 341, 349, 357, 365, 373, 381] chunk10_28_0 (by decide +kernel)

private def chunk10_29_0 : List Tree := [(.raw 1)]
theorem chunk10_29_0_ok : Covered (grp batch10 29) [389, 397, 405, 413, 421, 429, 437, 445] :=
  run_ok (grp batch10 29) [389, 397, 405, 413, 421, 429, 437, 445] chunk10_29_0 (by decide +kernel)

private def chunk10_30_0 : List Tree := [(.raw 1)]
theorem chunk10_30_0_ok : Covered (grp batch10 30) [465, 467, 473, 475] :=
  run_ok (grp batch10 30) [465, 467, 473, 475] chunk10_30_0 (by decide +kernel)

private def chunk10_31_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 5 1 (.net 6) (.net 4)), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk10_31_0_ok : Covered (grp batch10 31) [261, 263, 269, 271, 277, 279, 285, 287, 293, 295, 301, 303, 309, 311, 317, 319, 325, 327, 333, 335, 341, 343, 349, 351, 357, 359, 365, 367, 373, 375, 381, 383, 389, 391, 397, 399, 405, 407, 413, 415, 421, 423, 429, 431, 437, 439, 445, 447, 453, 455, 461, 463, 469, 471, 477, 479, 485, 487, 493, 495, 501, 503, 509, 511] :=
  run_ok (grp batch10 31) [261, 263, 269, 271, 277, 279, 285, 287, 293, 295, 301, 303, 309, 311, 317, 319, 325, 327, 333, 335, 341, 343, 349, 351, 357, 359, 365, 367, 373, 375, 381, 383, 389, 391, 397, 399, 405, 407, 413, 415, 421, 423, 429, 431, 437, 439, 445, 447, 453, 455, 461, 463, 469, 471, 477, 479, 485, 487, 493, 495, 501, 503, 509, 511] chunk10_31_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
