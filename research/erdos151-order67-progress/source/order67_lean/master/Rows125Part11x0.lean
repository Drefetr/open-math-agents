import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk11_0_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 0 2 (.net 5) (.net 4)), (.fork 0 2 (.net 5) (.net 4)), (.net 1), (.raw 1), (.raw 1), (.fork 0 2 (.net 5) (.net 4)), (.fork 0 2 (.net 5) (.net 4)), (.net 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.net 1), (.net 1), .paid]
theorem chunk11_0_0_ok : Covered (grp batch11 0) [31, 63, 95, 127, 159, 191, 217, 219, 221, 223, 249, 251, 253, 255, 287, 295, 303, 311, 319, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch11 0) [31, 63, 95, 127, 159, 191, 217, 219, 221, 223, 249, 251, 253, 255, 287, 295, 303, 311, 319, 351, 359, 367, 375, 383, 415, 423, 431, 439, 447, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk11_0_0 (by decide +kernel)

private def chunk11_1_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk11_1_0_ok : Covered (grp batch11 1) [47, 111, 175, 233, 235, 237, 239, 279, 343, 407, 465, 467, 469, 471] :=
  run_ok (grp batch11 1) [47, 111, 175, 233, 235, 237, 239, 279, 343, 407, 465, 467, 469, 471] chunk11_1_0 (by decide +kernel)

private def chunk11_2_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk11_2_0_ok : Covered (grp batch11 2) [55, 119, 183, 241, 243, 245, 247, 271, 335, 399, 457, 459, 461, 463] :=
  run_ok (grp batch11 2) [55, 119, 183, 241, 243, 245, 247, 271, 335, 399, 457, 459, 461, 463] chunk11_2_0 (by decide +kernel)

private def chunk11_3_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk11_3_0_ok : Covered (grp batch11 3) [91, 123, 157, 189, 347, 355, 363, 371, 379, 413, 421, 429, 437, 445] :=
  run_ok (grp batch11 3) [91, 123, 157, 189, 347, 355, 363, 371, 379, 413, 421, 429, 437, 445] chunk11_3_0 (by decide +kernel)

private def chunk11_4_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk11_4_0_ok : Covered (grp batch11 4) [93, 125, 155, 187, 349, 357, 365, 373, 381, 411, 419, 427, 435, 443] :=
  run_ok (grp batch11 4) [93, 125, 155, 187, 349, 357, 365, 373, 381, 411, 419, 427, 435, 443] chunk11_4_0 (by decide +kernel)

private def chunk11_5_0 : List Tree := []
theorem chunk11_5_0_ok : Covered (grp batch11 5) [107, 173, 339, 405] :=
  run_ok (grp batch11 5) [107, 173, 339, 405] chunk11_5_0 (by decide +kernel)

private def chunk11_6_0 : List Tree := []
theorem chunk11_6_0_ok : Covered (grp batch11 6) [109, 171, 341, 403] :=
  run_ok (grp batch11 6) [109, 171, 341, 403] chunk11_6_0 (by decide +kernel)

private def chunk11_7_0 : List Tree := []
theorem chunk11_7_0_ok : Covered (grp batch11 7) [115, 181, 331, 397] :=
  run_ok (grp batch11 7) [115, 181, 331, 397] chunk11_7_0 (by decide +kernel)

private def chunk11_8_0 : List Tree := []
theorem chunk11_8_0_ok : Covered (grp batch11 8) [117, 179, 333, 395] :=
  run_ok (grp batch11 8) [117, 179, 333, 395] chunk11_8_0 (by decide +kernel)

private def chunk11_9_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 6 1 (.net 6) (.net 5)))), (.net 4), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 7 1 (.net 6) (.net 5)))), (.net 4), (.raw 1), (.raw 1), (.net 5), (.raw 1), (.raw 1), (.raw 1), (.net 4), (.raw 1), (.raw 1), (.fork 8 1 (.raw 1) (.net 4)), (.raw 1), (.net 1), (.net 1), .paid]
theorem chunk11_9_0_ok : Covered (grp batch11 9) [263, 271, 279, 287, 295, 303, 311, 319, 327, 335, 343, 351, 359, 367, 375, 383, 391, 399, 407, 415, 423, 431, 439, 447, 455, 463, 471, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch11 9) [263, 271, 279, 287, 295, 303, 311, 319, 327, 335, 343, 351, 359, 367, 375, 383, 391, 399, 407, 415, 423, 431, 439, 447, 455, 463, 471, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk11_9_0 (by decide +kernel)

private def chunk11_10_0 : List Tree := [(.raw 1)]
theorem chunk11_10_0_ok : Covered (grp batch11 10) [467, 475] :=
  run_ok (grp batch11 10) [467, 475] chunk11_10_0 (by decide +kernel)

private def chunk11_11_0 : List Tree := [(.raw 1)]
theorem chunk11_11_0_ok : Covered (grp batch11 11) [469, 477] :=
  run_ok (grp batch11 11) [469, 477] chunk11_11_0 (by decide +kernel)

private def chunk11_12_0 : List Tree := []
theorem chunk11_12_0_ok : Covered (grp batch11 12) [261, 269, 325, 333] :=
  run_ok (grp batch11 12) [261, 269, 325, 333] chunk11_12_0 (by decide +kernel)

private def chunk11_13_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 8 1 (.raw 1) (.fork 4 1 (.net 12) (.net 6))), (.raw 1), (.net 4), (.raw 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.raw 1), (.net 1), (.raw 1), (.net 4), (.net 1), .paid]
theorem chunk11_13_0_ok : Covered (grp batch11 13) [263, 271, 279, 287, 293, 295, 301, 303, 309, 311, 317, 319, 327, 335, 343, 351, 357, 359, 365, 367, 373, 375, 381, 383, 391, 399, 405, 407, 413, 415, 421, 423, 429, 431, 437, 439, 445, 447, 455, 463, 469, 471, 477, 479, 485, 487, 493, 495, 501, 503, 509, 511] :=
  run_ok (grp batch11 13) [263, 271, 279, 287, 293, 295, 301, 303, 309, 311, 317, 319, 327, 335, 343, 351, 357, 359, 365, 367, 373, 375, 381, 383, 391, 399, 405, 407, 413, 415, 421, 423, 429, 431, 437, 439, 445, 447, 455, 463, 469, 471, 477, 479, 485, 487, 493, 495, 501, 503, 509, 511] chunk11_13_0 (by decide +kernel)

private def chunk11_14_0 : List Tree := []
theorem chunk11_14_0_ok : Covered (grp batch11 14) [277, 285, 341, 349] :=
  run_ok (grp batch11 14) [277, 285, 341, 349] chunk11_14_0 (by decide +kernel)

private def chunk11_15_0 : List Tree := []
theorem chunk11_15_0_ok : Covered (grp batch11 15) [389, 397, 453, 461] :=
  run_ok (grp batch11 15) [389, 397, 453, 461] chunk11_15_0 (by decide +kernel)

private def chunk11_16_0 : List Tree := []
theorem chunk11_16_0_ok : Covered (grp batch11 16) [259, 267, 323, 331, 387, 395, 451, 459] :=
  run_ok (grp batch11 16) [259, 267, 323, 331, 387, 395, 451, 459] chunk11_16_0 (by decide +kernel)

private def chunk11_17_0 : List Tree := []
theorem chunk11_17_0_ok : Covered (grp batch11 17) [261, 269, 325, 333, 389, 397, 453, 461] :=
  run_ok (grp batch11 17) [261, 269, 325, 333, 389, 397, 453, 461] chunk11_17_0 (by decide +kernel)

private def chunk11_18_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk11_18_0_ok : Covered (grp batch11 18) [263, 271, 279, 287, 289, 291, 293, 295, 297, 299, 301, 303, 305, 307, 309, 311, 313, 315, 317, 319, 327, 335, 343, 351, 353, 355, 357, 359, 361, 363, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 391, 399, 407, 415, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 455, 463, 471, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch11 18) [263, 271, 279, 287, 289, 291, 293, 295, 297, 299, 301, 303, 305, 307, 309, 311, 313, 315, 317, 319, 327, 335, 343, 351, 353, 355, 357, 359, 361, 363, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 391, 399, 407, 415, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 455, 463, 471, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk11_18_0 (by decide +kernel)

private def chunk11_19_0 : List Tree := [(.raw 1)]
theorem chunk11_19_0_ok : Covered (grp batch11 19) [275, 283, 339, 347, 403, 411, 467, 475] :=
  run_ok (grp batch11 19) [275, 283, 339, 347, 403, 411, 467, 475] chunk11_19_0 (by decide +kernel)

private def chunk11_20_0 : List Tree := [(.raw 1)]
theorem chunk11_20_0_ok : Covered (grp batch11 20) [277, 285, 341, 349, 405, 413, 469, 477] :=
  run_ok (grp batch11 20) [277, 285, 341, 349, 405, 413, 469, 477] chunk11_20_0 (by decide +kernel)

private def chunk11_21_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), (.raw 1), .paid, (.raw 1), (.raw 1), .paid, (.raw 1), .paid, .paid, .paid]
theorem chunk11_21_0_ok : Covered (grp batch11 21) [7, 15, 23, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 135, 143, 151, 159, 167, 175, 183, 191, 199, 207, 215, 223, 231, 239, 247, 255, 263, 271, 279, 287, 289, 291, 293, 295, 297, 299, 301, 303, 305, 307, 309, 311, 313, 315, 317, 319, 327, 335, 343, 351, 353, 355, 357, 359, 361, 363, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 391, 399, 407, 415, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 455, 463, 471, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] :=
  run_ok (grp batch11 21) [7, 15, 23, 31, 39, 47, 55, 63, 71, 79, 87, 95, 103, 111, 119, 127, 135, 143, 151, 159, 167, 175, 183, 191, 199, 207, 215, 223, 231, 239, 247, 255, 263, 271, 279, 287, 289, 291, 293, 295, 297, 299, 301, 303, 305, 307, 309, 311, 313, 315, 317, 319, 327, 335, 343, 351, 353, 355, 357, 359, 361, 363, 365, 367, 369, 371, 373, 375, 377, 379, 381, 383, 391, 399, 407, 415, 417, 419, 421, 423, 425, 427, 429, 431, 433, 435, 437, 439, 441, 443, 445, 447, 455, 463, 471, 479, 481, 483, 485, 487, 489, 491, 493, 495, 497, 499, 501, 503, 505, 507, 509, 511] chunk11_21_0 (by decide +kernel)

private def chunk11_22_0 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk11_22_0_ok : Covered (grp batch11 22) [35, 43, 51, 59, 99, 107, 115, 123, 163, 171, 179, 187, 227, 235, 243, 251, 261, 269, 277, 285, 325, 333, 341, 349, 389, 397, 405, 413, 453, 461, 469, 477] :=
  run_ok (grp batch11 22) [35, 43, 51, 59, 99, 107, 115, 123, 163, 171, 179, 187, 227, 235, 243, 251, 261, 269, 277, 285, 325, 333, 341, 349, 389, 397, 405, 413, 453, 461, 469, 477] chunk11_22_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
