import order67_lean.master.PairGame

/-! Winning games for light sites on the eight- and nine-vertex links. -/
namespace Erdos151.Order67.Master.PairGame
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def r1 : List Nat := [216, 160, 224, 33, 33, 30, 5, 7]
local instance : NeZero r1.length := ⟨by decide⟩
private def p0 : Round := ⟨r1, [2, 7], 2,
  (.read 0 6 (.read 1 5 (.either 7 0 false 1 false (.plain 225 false) (.twin 218 35)) (.either 7 0 false 1 true (.plain 225 false) (.twin 216 33))) (.read 1 5 (.either 7 0 true 1 false (.plain 26 true) (.twin 218 35)) (.either 7 0 true 1 true (.plain 26 true) (.twin 216 33))))⟩
private def r5 : List Nat := [40, 96, 192, 81, 136, 131, 14, 52]
local instance : NeZero r5.length := ⟨by decide⟩
private def p1 : Round := ⟨r5, [4, 3], 4,
  (.read 5 7 (.read 2 7 (.either 3 0 false 6 false (.plain 143 false) (.plain 232 false)) (.either 3 0 true 6 false (.plain 96 true) (.plain 232 false))) (.read 2 7 (.either 3 0 false 6 true (.plain 143 false) (.plain 7 true)) (.either 3 0 true 6 true (.plain 96 true) (.plain 7 true))))⟩
private def p2 : Round := ⟨r5, [2, 7], 2,
  (.read 3 6 (.read 1 6 (.either 7 4 false 5 false (.plain 211 false) (.plain 232 false)) (.either 7 4 true 5 false (.plain 40 true) (.plain 232 false))) (.read 1 6 (.either 7 4 false 5 true (.plain 211 false) (.plain 19 true)) (.either 7 4 true 5 true (.plain 40 true) (.plain 19 true))))⟩
private def p3 : Round := ⟨r5, [1, 5], 1,
  (.read 3 6 (.read 2 7 (.either 5 0 true 7 false (.plain 140 true) (.plain 232 false)) (.either 5 0 false 7 false (.plain 113 false) (.plain 232 false))) (.read 2 7 (.either 5 0 true 7 true (.plain 140 true) (.plain 21 true)) (.either 5 0 false 7 true (.plain 113 false) (.plain 21 true))))⟩
private def p4 : Round := ⟨r5, [0, 3], 0,
  (.read 5 7 (.read 1 6 (.either 3 4 true 6 false (.plain 194 true) (.plain 232 false)) (.either 3 4 false 6 false (.plain 60 false) (.plain 232 false))) (.read 1 6 (.either 3 4 true 6 true (.plain 194 true) (.plain 22 true)) (.either 3 4 false 6 true (.plain 60 false) (.plain 22 true))))⟩
private def p5 : Round := ⟨r5, [5, 7], 5,
  (.read 1 6 (.read 0 3 (.either 7 2 false 4 false (.plain 143 false) (.plain 211 false)) (.either 7 2 true 4 false (.plain 80 true) (.plain 211 false))) (.read 0 3 (.either 7 2 false 4 true (.plain 143 false) (.plain 12 true)) (.either 7 2 true 4 true (.plain 80 true) (.plain 12 true))))⟩
private def p6 : Round := ⟨r5, [2, 6], 2,
  (.read 5 7 (.read 4 7 (.either 6 1 false 3 false (.plain 211 false) (.plain 232 false)) (.either 6 1 true 3 false (.plain 40 true) (.plain 232 false))) (.read 4 7 (.either 6 1 false 3 true (.plain 211 false) (.plain 19 true)) (.either 6 1 true 3 true (.plain 40 true) (.plain 19 true))))⟩
private def p7 : Round := ⟨r5, [0, 5], 0,
  (.read 3 6 (.read 4 7 (.either 5 1 true 7 false (.plain 208 true) (.plain 232 false)) (.either 5 1 false 7 false (.plain 46 false) (.plain 232 false))) (.read 4 7 (.either 5 1 true 7 true (.plain 208 true) (.plain 22 true)) (.either 5 1 false 7 true (.plain 46 false) (.plain 22 true))))⟩
private def p8 : Round := ⟨r5, [3, 6], 3,
  (.read 4 7 (.read 0 5 (.either 6 1 false 2 false (.plain 211 false) (.plain 117 false)) (.either 6 1 false 2 true (.plain 211 false) (.plain 130 true))) (.read 0 5 (.either 6 1 true 2 false (.plain 36 true) (.plain 117 false)) (.either 6 1 true 2 true (.plain 36 true) (.plain 130 true))))⟩
private def p9 : Round := ⟨r5, [1, 6], 1,
  (.read 5 7 (.read 0 3 (.either 6 2 true 3 false (.plain 137 true) (.plain 232 false)) (.either 6 2 false 3 false (.plain 116 false) (.plain 232 false))) (.read 0 3 (.either 6 2 true 3 true (.plain 137 true) (.plain 21 true)) (.either 6 2 false 3 true (.plain 116 false) (.plain 21 true))))⟩
private def p10 : Round := ⟨r5, [4, 7], 4,
  (.read 3 6 (.read 0 3 (.either 7 2 false 5 false (.plain 143 false) (.plain 232 false)) (.either 7 2 true 5 false (.plain 96 true) (.plain 232 false))) (.read 0 3 (.either 7 2 false 5 true (.plain 143 false) (.plain 7 true)) (.either 7 2 true 5 true (.plain 96 true) (.plain 7 true))))⟩
private def r6 : List Nat := [40, 112, 192, 17, 138, 131, 6, 52]
local instance : NeZero r6.length := ⟨by decide⟩
private def p11 : Round := ⟨r6, [3, 4], 3,
  (.read 5 7 (.read 1 5 (.either 4 1 true 7 true (.plain 224 true) (.plain 38 true)) (.either 4 1 true 7 false (.plain 224 true) (.plain 209 false))) (.read 1 5 (.either 4 1 false 7 true (.plain 23 false) (.plain 38 true)) (.either 4 1 false 7 false (.plain 23 false) (.plain 209 false))))⟩
private def p12 : Round := ⟨r6, [2, 7], 2,
  (.read 1 4 (.read 1 5 (.either 7 4 true 5 true (.plain 42 true) (.plain 19 true)) (.either 7 4 false 5 true (.plain 209 false) (.plain 19 true))) (.read 1 5 (.either 7 4 true 5 false (.plain 42 true) (.plain 232 false)) (.either 7 4 false 5 false (.plain 209 false) (.plain 232 false))))⟩
private def p13 : Round := ⟨r6, [0, 5], 0,
  (.read 1 4 (.read 4 7 (.either 5 1 true 7 true (.plain 208 true) (.plain 22 true)) (.either 5 1 false 7 true (.plain 46 false) (.plain 22 true))) (.read 4 7 (.either 5 1 true 7 false (.plain 208 true) (.plain 232 false)) (.either 5 1 false 7 false (.plain 46 false) (.plain 232 false))))⟩
private def p14 : Round := ⟨r6, [6, 1], 6,
  (.read 5 7 (.read 4 7 (.either 1 4 true 5 true (.plain 168 true) (.plain 145 true)) (.either 1 4 true 5 false (.plain 168 true) (.plain 46 false))) (.read 4 7 (.either 1 4 false 5 true (.plain 23 false) (.plain 145 true)) (.either 1 4 false 5 false (.plain 23 false) (.plain 46 false))))⟩
private def r8 : List Nat := [440, 320, 448, 65, 65, 65, 62, 5, 7]
local instance : NeZero r8.length := ⟨by decide⟩
private def p15 : Round := ⟨r8, [2, 8], 2,
  (.read 0 7 (.read 1 6 (.either 8 0 false 1 false (.plain 449 false) (.twin 442 67)) (.either 8 0 false 1 true (.plain 449 false) (.twin 440 65))) (.read 1 6 (.either 8 0 true 1 false (.plain 58 true) (.twin 442 67)) (.either 8 0 true 1 true (.plain 58 true) (.twin 440 65))))⟩
private def r16 : List Nat := [176, 192, 192, 320, 257, 65, 46, 263, 152]
local instance : NeZero r16.length := ⟨by decide⟩
private def p16 : Round := ⟨r16, [4, 8], 4,
  (.read 0 7 (.read 0 5 (.either 8 3 false 7 false (.plain 303 false) (.plain 449 false)) (.either 8 3 true 7 false (.plain 192 true) (.plain 449 false))) (.read 0 5 (.either 8 3 false 7 true (.plain 303 false) (.plain 46 true)) (.either 8 3 true 7 true (.plain 192 true) (.plain 46 true))))⟩
private def p17 : Round := ⟨r16, [4, 0], 4,
  (.read 7 8 (.read 3 8 (.either 0 5 false 7 false (.plain 303 false) (.plain 449 false)) (.either 0 5 true 7 false (.plain 192 true) (.plain 449 false))) (.read 3 8 (.either 0 5 false 7 true (.plain 303 false) (.plain 46 true)) (.either 0 5 true 7 true (.plain 192 true) (.plain 46 true))))⟩
private def r19 : List Nat := [92, 224, 385, 161, 161, 282, 259, 30, 100]
local instance : NeZero r19.length := ⟨by decide⟩
private def p18 : Round := ⟨r19, [7, 2], 7,
  (.read 0 6 (.either 2 0 false 8 true (.win 101) (.win 97)) (.either 2 0 true 8 false (.win 282) (.win 286)))⟩
private def p19 : Round := ⟨r19, [7, 3], 7,
  (.read 0 4 (.read 4 5 (.either 3 0 false 5 false (.win 283) (.win 124)) (.either 3 0 false 5 true (.win 283) (.win 259))) (.read 4 5 (.either 3 0 true 5 false (.win 100) (.win 124)) (.either 3 0 true 5 true (.win 100) (.win 259))))⟩
private def p20 : Round := ⟨r19, [7, 1], 7,
  (.read 5 8 (.either 1 5 false 6 true (.win 291) (.win 289)) (.either 1 5 true 6 false (.win 92) (.win 94)))⟩
private def p21 : Round := ⟨r19, [7, 4], 7,
  (.read 0 3 (.read 3 5 (.either 4 0 false 5 false (.win 283) (.win 124)) (.either 4 0 false 5 true (.win 283) (.win 259))) (.read 3 5 (.either 4 0 true 5 false (.win 100) (.win 124)) (.either 4 0 true 5 true (.win 100) (.win 259))))⟩
private def r22 : List Nat := [80, 192, 384, 160, 161, 280, 259, 30, 100]
local instance : NeZero r22.length := ⟨by decide⟩
private def p22 : Round := ⟨r22, [6, 8], 6,
  (.read 1 7 (.read 0 4 (.either 8 2 false 5 false (.plain 287 false) (.plain 419 false)) (.either 8 2 true 5 false (.plain 160 true) (.plain 419 false))) (.read 0 4 (.either 8 2 false 5 true (.plain 287 false) (.plain 28 true)) (.either 8 2 true 5 true (.plain 160 true) (.plain 28 true))))⟩
private def p23 : Round := ⟨r22, [5, 4, 8], 5,
  (.read 0 6 (.read 3 7 (.either 4 0 false 7 false (.read 2 7 (.plain 197 true) (.plain 283 false)) (.either 8 2 true 6 false (.plain 193 true) (.plain 472 false))) (.either 4 0 false 7 true (.read 2 7 (.plain 197 true) (.plain 283 false)) (.either 8 2 true 6 true (.plain 193 true) (.plain 7 true)))) (.read 3 7 (.either 4 0 true 7 false (.read 2 7 (.plain 196 true) (.plain 282 false)) (.either 8 2 false 6 false (.plain 286 false) (.plain 472 false))) (.either 4 0 true 7 true (.read 2 7 (.plain 196 true) (.plain 282 false)) (.either 8 2 false 6 true (.plain 286 false) (.plain 7 true)))))⟩
private def r23 : List Nat := [80, 192, 384, 160, 129, 264, 259, 30, 100]
local instance : NeZero r23.length := ⟨by decide⟩
private def p24 : Round := ⟨r23, [6, 8], 6,
  (.read 1 7 (.read 0 4 (.either 8 2 false 5 false (.plain 287 false) (.plain 419 false)) (.either 8 2 true 5 false (.plain 160 true) (.plain 419 false))) (.read 0 4 (.either 8 2 false 5 true (.plain 287 false) (.plain 28 true)) (.either 8 2 true 5 true (.plain 160 true) (.plain 28 true))))⟩
private def r25 : List Nat := [80, 192, 384, 160, 33, 280, 259, 14, 100]
local instance : NeZero r25.length := ⟨by decide⟩
private def p25 : Round := ⟨r25, [2, 7], 2,
  (.read 6 8 (.read 5 8 (.either 7 1 false 3 false (.plain 419 false) (.plain 472 false)) (.either 7 1 true 3 false (.plain 88 true) (.plain 472 false))) (.read 5 8 (.either 7 1 false 3 true (.plain 419 false) (.plain 35 true)) (.either 7 1 true 3 true (.plain 88 true) (.plain 35 true))))⟩
private def p26 : Round := ⟨r25, [5, 8], 5,
  (.read 3 7 (.read 0 4 (.either 8 2 false 6 false (.plain 287 false) (.plain 472 false)) (.either 8 2 true 6 false (.plain 192 true) (.plain 472 false))) (.read 0 4 (.either 8 2 false 6 true (.plain 287 false) (.plain 7 true)) (.either 8 2 true 6 true (.plain 192 true) (.plain 7 true))))⟩
private def p27 : Round := ⟨r25, [3, 7], 3,
  (.read 5 8 (.read 0 4 (.either 7 1 false 2 true (.plain 419 false) (.plain 275 true)) (.either 7 1 false 2 false (.plain 419 false) (.plain 228 false))) (.read 0 4 (.either 7 1 true 2 true (.plain 84 true) (.plain 275 true)) (.either 7 1 true 2 false (.plain 84 true) (.plain 228 false))))⟩
private def p28 : Round := ⟨r25, [6, 8], 6,
  (.read 1 7 (.read 0 4 (.either 8 2 false 5 false (.plain 287 false) (.plain 419 false)) (.either 8 2 true 5 false (.plain 160 true) (.plain 419 false))) (.read 0 4 (.either 8 2 false 5 true (.plain 287 false) (.plain 28 true)) (.either 8 2 true 5 true (.plain 160 true) (.plain 28 true))))⟩
private def p29 : Round := ⟨r25, [0, 6], 0,
  (.read 3 7 (.read 5 8 (.either 6 1 true 8 false (.plain 416 true) (.plain 472 false)) (.either 6 1 false 8 false (.plain 94 false) (.plain 472 false))) (.read 5 8 (.either 6 1 true 8 true (.plain 416 true) (.plain 38 true)) (.either 6 1 false 8 true (.plain 94 false) (.plain 38 true))))⟩
private def p30 : Round := ⟨r25, [1, 7], 1,
  (.read 6 8 (.read 0 4 (.either 7 2 true 3 false (.plain 281 true) (.plain 472 false)) (.either 7 2 false 3 false (.plain 228 false) (.plain 472 false))) (.read 0 4 (.either 7 2 true 3 true (.plain 281 true) (.plain 37 true)) (.either 7 2 false 3 true (.plain 228 false) (.plain 37 true))))⟩
private def p31 : Round := ⟨r25, [4, 5], 4,
  (.read 6 8 (.read 1 7 (.either 5 3 true 8 false (.plain 448 true) (.plain 419 false)) (.either 5 3 true 8 true (.plain 448 true) (.plain 76 true))) (.read 1 7 (.either 5 3 false 8 false (.plain 47 false) (.plain 419 false)) (.either 5 3 false 8 true (.plain 47 false) (.plain 76 true))))⟩
private def p32 : Round := ⟨r25, [1, 6], 1,
  (.read 3 7 (.read 2 8 (.either 6 0 true 8 false (.plain 284 true) (.plain 472 false)) (.either 6 0 false 8 false (.plain 225 false) (.plain 472 false))) (.read 2 8 (.either 6 0 true 8 true (.plain 284 true) (.plain 37 true)) (.either 6 0 false 8 true (.plain 225 false) (.plain 37 true))))⟩
private def p33 : Round := ⟨r25, [3, 5], 3,
  (.read 1 7 (.read 2 8 (.either 5 4 true 8 false (.plain 263 true) (.plain 419 false)) (.either 5 4 false 8 false (.plain 240 false) (.plain 419 false))) (.read 2 8 (.either 5 4 true 8 true (.plain 263 true) (.plain 84 true)) (.either 5 4 false 8 true (.plain 240 false) (.plain 84 true))))⟩
private def p34 : Round := ⟨r25, [2, 8], 2,
  (.read 3 7 (.read 1 7 (.either 8 5 false 6 false (.plain 419 false) (.plain 472 false)) (.either 8 5 true 6 false (.plain 88 true) (.plain 472 false))) (.read 1 7 (.either 8 5 false 6 true (.plain 419 false) (.plain 35 true)) (.either 8 5 true 6 true (.plain 88 true) (.plain 35 true))))⟩
private def r26 : List Nat := [80, 192, 384, 160, 161, 280, 3, 30, 36]
local instance : NeZero r26.length := ⟨by decide⟩
private def p35 : Round := ⟨r26, [4, 5], 4,
  (.read 0 6 (.read 3 7 (.either 5 3 false 8 false (.twin 456 47) (.plain 481 false)) (.either 5 3 true 8 false (.twin 448 39) (.plain 481 false))) (.read 3 7 (.either 5 3 false 8 true (.twin 456 47) (.plain 14 true)) (.either 5 3 true 8 true (.twin 448 39) (.plain 14 true))))⟩
private def r27 : List Nat := [80, 224, 384, 160, 129, 266, 259, 30, 100]
local instance : NeZero r27.length := ⟨by decide⟩
private def p36 : Round := ⟨r27, [1, 5, 6], 1,
  (.read 2 8 (.read 3 7 (.either 5 3 false 8 false (.twin 393 124) (.either 6 0 true 8 false (.plain 284 true) (.twin 417 348))) (.either 5 3 true 8 false (.twin 385 116) (.either 6 0 true 8 false (.plain 284 true) (.twin 417 348)))) (.read 3 7 (.either 5 3 false 8 true (.twin 393 124) (.either 6 0 false 8 true (.plain 225 false) (.twin 161 92))) (.either 5 3 true 8 true (.twin 385 116) (.either 6 0 false 8 true (.plain 225 false) (.twin 161 92)))))⟩
private def p37 : Round := ⟨r27, [5, 1, 8], 5,
  (.read 3 7 (.read 0 4 (.either 1 6 true 7 false (.either 8 2 false 6 true (.plain 287 false) (.twin 385 31)) (.plain 395 false)) (.either 1 6 false 7 false (.either 8 2 true 6 false (.plain 192 true) (.twin 448 94)) (.plain 395 false))) (.read 0 4 (.either 1 6 true 7 true (.either 8 2 false 6 true (.plain 287 false) (.twin 385 31)) (.plain 84 true)) (.either 1 6 false 7 true (.either 8 2 true 6 false (.plain 192 true) (.twin 448 94)) (.plain 84 true))))⟩
private def p38 : Round := ⟨r27, [6, 1, 8], 6,
  (.read 3 7 (.either 1 5 true 7 false (.read 0 4 (.either 8 2 false 5 true (.plain 287 false) (.twin 393 30)) (.either 8 2 true 5 true (.plain 160 true) (.twin 393 30))) (.plain 395 false)) (.either 1 5 false 7 true (.read 0 4 (.either 8 2 false 5 false (.plain 287 false) (.twin 417 54)) (.either 8 2 true 5 false (.plain 160 true) (.twin 417 54))) (.plain 52 true)))⟩
private def p39 : Round := ⟨r27, [8, 5, 6], 8,
  (.read 2 7 (.read 1 7 (.either 5 1 false 3 true (.either 6 0 false 1 false (.plain 229 false) (.twin 163 94)) (.plain 131 true)) (.either 5 1 true 3 false (.either 6 0 false 1 true (.plain 229 false) (.twin 161 92)) (.plain 124 false))) (.read 1 7 (.either 5 1 false 3 true (.either 6 0 true 1 false (.plain 26 true) (.twin 163 94)) (.plain 131 true)) (.either 5 1 true 3 false (.either 6 0 true 1 true (.plain 26 true) (.twin 161 92)) (.plain 124 false))))⟩
private def r28 : List Nat := [80, 96, 384, 160, 161, 282, 259, 28, 100]
local instance : NeZero r28.length := ⟨by decide⟩
private def p40 : Round := ⟨r28, [6, 8], 6,
  (.read 1 5 (.read 0 4 (.either 8 2 false 5 false (.plain 287 false) (.plain 419 false)) (.either 8 2 true 5 false (.plain 160 true) (.plain 419 false))) (.read 0 4 (.either 8 2 false 5 true (.plain 287 false) (.plain 28 true)) (.either 8 2 true 5 true (.plain 160 true) (.plain 28 true))))⟩
private def p41 : Round := ⟨r28, [4, 7], 4,
  (.read 0 6 (.read 3 5 (.either 7 2 false 3 false (.plain 229 false) (.twin 395 108)) (.either 7 2 false 3 true (.plain 229 false) (.twin 387 100))) (.read 3 5 (.either 7 2 true 3 false (.plain 266 true) (.twin 395 108)) (.either 7 2 true 3 true (.plain 266 true) (.twin 387 100))))⟩
private def r31 : List Nat := [88, 192, 384, 161, 161, 280, 259, 30, 100]
local instance : NeZero r31.length := ⟨by decide⟩
private def p42 : Round := ⟨r31, [6, 8], 6,
  (.read 1 7 (.read 2 7 (.either 8 2 false 5 false (.twin 286 165) (.plain 419 false)) (.either 8 2 true 5 false (.twin 282 161) (.plain 419 false))) (.read 2 7 (.either 8 2 false 5 true (.twin 286 165) (.plain 28 true)) (.either 8 2 true 5 true (.twin 282 161) (.plain 28 true))))⟩
private def r32 : List Nat := [88, 192, 384, 33, 161, 280, 259, 22, 100]
local instance : NeZero r32.length := ⟨by decide⟩
private def p43 : Round := ⟨r32, [2, 7], 2,
  (.read 6 8 (.read 5 8 (.either 7 1 false 4 false (.plain 419 false) (.plain 472 false)) (.either 7 1 true 4 false (.plain 88 true) (.plain 472 false))) (.read 5 8 (.either 7 1 false 4 true (.plain 419 false) (.plain 35 true)) (.either 7 1 true 4 true (.plain 88 true) (.plain 35 true))))⟩
private def p44 : Round := ⟨r32, [5, 8], 5,
  (.read 4 7 (.read 0 6 (.either 8 2 true 6 false (.plain 193 true) (.plain 472 false)) (.either 8 2 false 6 false (.plain 286 false) (.plain 472 false))) (.read 0 6 (.either 8 2 true 6 true (.plain 193 true) (.plain 7 true)) (.either 8 2 false 6 true (.plain 286 false) (.plain 7 true))))⟩
private def p45 : Round := ⟨r32, [6, 8], 6,
  (.read 1 7 (.read 2 7 (.either 8 2 false 5 false (.twin 286 165) (.plain 419 false)) (.either 8 2 true 5 false (.twin 282 161) (.plain 419 false))) (.read 2 7 (.either 8 2 false 5 true (.twin 286 165) (.plain 28 true)) (.either 8 2 true 5 true (.twin 282 161) (.plain 28 true))))⟩
private def p46 : Round := ⟨r32, [0, 6], 0,
  (.read 4 7 (.read 5 8 (.either 6 1 true 8 false (.plain 416 true) (.plain 472 false)) (.either 6 1 false 8 false (.plain 94 false) (.plain 472 false))) (.read 5 8 (.either 6 1 true 8 true (.plain 416 true) (.plain 38 true)) (.either 6 1 false 8 true (.plain 94 false) (.plain 38 true))))⟩
private def p47 : Round := ⟨r32, [1, 7], 1,
  (.read 6 8 (.read 0 6 (.either 7 2 false 4 false (.plain 229 false) (.plain 472 false)) (.either 7 2 true 4 false (.plain 280 true) (.plain 472 false))) (.read 0 6 (.either 7 2 false 4 true (.plain 229 false) (.plain 37 true)) (.either 7 2 true 4 true (.plain 280 true) (.plain 37 true))))⟩
private def p48 : Round := ⟨r32, [1, 6], 1,
  (.read 4 7 (.read 2 8 (.either 6 0 true 8 false (.plain 284 true) (.plain 472 false)) (.either 6 0 false 8 false (.plain 225 false) (.plain 472 false))) (.read 2 8 (.either 6 0 true 8 true (.plain 284 true) (.plain 37 true)) (.either 6 0 false 8 true (.plain 225 false) (.plain 37 true))))⟩
private def p49 : Round := ⟨r32, [4, 7], 4,
  (.read 5 8 (.read 0 6 (.either 7 1 false 2 false (.plain 419 false) (.plain 229 false)) (.either 7 1 false 2 true (.plain 419 false) (.plain 266 true))) (.read 0 6 (.either 7 1 true 2 false (.plain 76 true) (.plain 229 false)) (.either 7 1 true 2 true (.plain 76 true) (.plain 266 true))))⟩
private def p50 : Round := ⟨r32, [2, 8], 2,
  (.read 4 7 (.read 1 7 (.either 8 5 false 6 false (.plain 419 false) (.plain 472 false)) (.either 8 5 true 6 false (.plain 88 true) (.plain 472 false))) (.read 1 7 (.either 8 5 false 6 true (.plain 419 false) (.plain 35 true)) (.either 8 5 true 6 true (.plain 88 true) (.plain 35 true))))⟩
private def r33 : List Nat := [88, 192, 384, 161, 161, 280, 3, 30, 36]
local instance : NeZero r33.length := ⟨by decide⟩
private def p51 : Round := ⟨r33, [3, 0, 5], 3,
  (.read 1 7 (.read 4 7 (.either 0 4 false 6 true (.either 5 4 false 8 false (.twin 464 55) (.plain 419 false)) (.read 2 8 (.plain 278 true) (.plain 163 false))) (.either 0 4 true 6 true (.either 5 4 true 8 false (.twin 448 39) (.plain 419 false)) (.read 2 8 (.plain 278 true) (.plain 163 false)))) (.read 4 7 (.either 0 4 false 6 false (.either 5 4 false 8 true (.twin 464 55) (.plain 84 true)) (.read 2 8 (.plain 340 true) (.plain 225 false))) (.either 0 4 true 6 false (.either 5 4 true 8 true (.twin 448 39) (.plain 84 true)) (.read 2 8 (.plain 340 true) (.plain 225 false)))))⟩
private def p52 : Round := ⟨r33, [4, 0, 5], 4,
  (.read 1 7 (.read 3 7 (.either 0 3 false 6 true (.either 5 3 false 8 false (.twin 456 47) (.plain 419 false)) (.read 2 8 (.plain 270 true) (.plain 163 false))) (.either 0 3 true 6 true (.either 5 3 true 8 false (.twin 448 39) (.plain 419 false)) (.read 2 8 (.plain 270 true) (.plain 163 false)))) (.read 3 7 (.either 0 3 false 6 false (.either 5 3 false 8 true (.twin 456 47) (.plain 76 true)) (.read 2 8 (.plain 332 true) (.plain 225 false))) (.either 0 3 true 6 false (.either 5 3 true 8 true (.twin 448 39) (.plain 76 true)) (.read 2 8 (.plain 332 true) (.plain 225 false)))))⟩
private def r34 : List Nat := [88, 224, 384, 129, 161, 274, 259, 30, 100]
local instance : NeZero r34.length := ⟨by decide⟩
private def p53 : Round := ⟨r34, [6, 1, 8], 6,
  (.read 4 5 (.either 1 5 false 7 true (.read 2 7 (.either 8 2 false 5 false (.twin 286 165) (.twin 417 62)) (.either 8 2 true 5 false (.twin 282 161) (.twin 417 62))) (.plain 60 true)) (.either 1 5 true 7 false (.read 2 7 (.either 8 2 false 5 true (.twin 286 165) (.twin 385 30)) (.either 8 2 true 5 true (.twin 282 161) (.twin 385 30))) (.plain 387 false)))⟩
private def p54 : Round := ⟨r34, [8, 5, 6], 8,
  (.read 2 7 (.read 1 7 (.either 5 1 false 4 true (.either 6 0 false 1 false (.plain 229 false) (.twin 163 94)) (.plain 131 true)) (.either 5 1 true 4 false (.either 6 0 false 1 true (.plain 229 false) (.twin 161 92)) (.plain 124 false))) (.read 1 7 (.either 5 1 false 4 true (.either 6 0 true 1 false (.plain 26 true) (.twin 163 94)) (.plain 131 true)) (.either 5 1 true 4 false (.either 6 0 true 1 true (.plain 26 true) (.twin 161 92)) (.plain 124 false))))⟩
private def r35 : List Nat := [88, 224, 384, 129, 33, 274, 259, 14, 100]
local instance : NeZero r35.length := ⟨by decide⟩
private def p55 : Round := ⟨r35, [3, 7], 3,
  (.read 0 4 (.read 0 6 (.either 7 1 false 2 false (.plain 403 false) (.plain 229 false)) (.either 7 1 false 2 true (.plain 403 false) (.plain 274 true))) (.read 0 6 (.either 7 1 true 2 false (.plain 100 true) (.plain 229 false)) (.either 7 1 true 2 true (.plain 100 true) (.plain 274 true))))⟩
private def p56 : Round := ⟨r35, [3, 0], 3,
  (.read 1 7 (.read 2 8 (.either 0 4 false 6 true (.plain 403 false) (.plain 278 true)) (.either 0 4 false 6 false (.plain 403 false) (.plain 225 false))) (.read 2 8 (.either 0 4 true 6 true (.plain 100 true) (.plain 278 true)) (.either 0 4 true 6 false (.plain 100 true) (.plain 225 false))))⟩
private def p57 : Round := ⟨r35, [1, 5, 6], 1,
  (.read 2 8 (.read 0 4 (.either 5 4 false 8 false (.twin 401 124) (.either 6 0 true 8 false (.plain 284 true) (.twin 417 348))) (.either 5 4 true 8 false (.twin 385 108) (.either 6 0 true 8 false (.plain 284 true) (.twin 417 348)))) (.read 0 4 (.either 5 4 false 8 true (.twin 401 124) (.either 6 0 false 8 true (.plain 225 false) (.twin 161 92))) (.either 5 4 true 8 true (.twin 385 108) (.either 6 0 false 8 true (.plain 225 false) (.twin 161 92)))))⟩
private def p58 : Round := ⟨r35, [5, 1, 8], 5,
  (.read 0 4 (.read 0 6 (.either 1 6 false 7 false (.either 8 2 true 6 false (.plain 193 true) (.twin 449 94)) (.plain 403 false)) (.either 1 6 true 7 false (.either 8 2 false 6 true (.plain 286 false) (.twin 385 30)) (.plain 403 false))) (.read 0 6 (.either 1 6 false 7 true (.either 8 2 true 6 false (.plain 193 true) (.twin 449 94)) (.plain 76 true)) (.either 1 6 true 7 true (.either 8 2 false 6 true (.plain 286 false) (.twin 385 30)) (.plain 76 true))))⟩
private def p59 : Round := ⟨r35, [6, 1, 8], 6,
  (.read 0 4 (.either 1 5 true 7 false (.read 2 7 (.either 8 2 false 5 true (.twin 286 165) (.twin 401 30)) (.either 8 2 true 5 true (.twin 282 161) (.twin 401 30))) (.plain 403 false)) (.either 1 5 false 7 true (.read 2 7 (.either 8 2 false 5 false (.twin 286 165) (.twin 417 46)) (.either 8 2 true 5 false (.twin 282 161) (.twin 417 46))) (.plain 44 true)))⟩
private def p60 : Round := ⟨r35, [8, 5, 6], 8,
  (.read 2 7 (.read 0 4 (.either 5 1 true 4 false (.either 6 0 false 1 true (.plain 229 false) (.plain 145 true)) (.read 1 7 (.plain 147 true) (.plain 124 false))) (.either 5 1 false 4 true (.either 6 0 false 1 false (.plain 229 false) (.plain 110 false)) (.read 1 7 (.plain 131 true) (.plain 108 false)))) (.read 0 4 (.either 5 1 true 4 false (.either 6 0 true 1 true (.plain 26 true) (.plain 145 true)) (.read 1 7 (.plain 147 true) (.plain 124 false))) (.either 5 1 false 4 true (.either 6 0 true 1 false (.plain 26 true) (.plain 110 false)) (.read 1 7 (.plain 131 true) (.plain 108 false)))))⟩
private def r36 : List Nat := [88, 96, 384, 161, 161, 282, 259, 28, 100]
local instance : NeZero r36.length := ⟨by decide⟩
private def p61 : Round := ⟨r36, [6, 8], 6,
  (.read 1 5 (.read 2 7 (.either 8 2 false 5 false (.twin 286 165) (.plain 419 false)) (.either 8 2 true 5 false (.twin 282 161) (.plain 419 false))) (.read 2 7 (.either 8 2 false 5 true (.twin 286 165) (.plain 28 true)) (.either 8 2 true 5 true (.twin 282 161) (.plain 28 true))))⟩
private def r37 : List Nat := [88, 96, 384, 33, 161, 282, 259, 20, 100]
local instance : NeZero r37.length := ⟨by decide⟩
private def p62 : Round := ⟨r37, [0, 4], 0,
  (.read 3 5 (.read 2 7 (.either 4 5 false 7 false (.plain 124 false) (.twin 410 228)) (.either 4 5 false 7 true (.plain 124 false) (.twin 282 100))) (.read 2 7 (.either 4 5 true 7 false (.plain 386 true) (.twin 410 228)) (.either 4 5 true 7 true (.plain 386 true) (.twin 282 100))))⟩
private def p63 : Round := ⟨r37, [6, 8], 6,
  (.read 1 5 (.read 2 7 (.either 8 2 false 5 false (.twin 286 165) (.plain 419 false)) (.either 8 2 true 5 false (.twin 282 161) (.plain 419 false))) (.read 2 7 (.either 8 2 false 5 true (.twin 286 165) (.plain 28 true)) (.either 8 2 true 5 true (.twin 282 161) (.plain 28 true))))⟩
private def r39 : List Nat := [88, 224, 384, 33, 33, 282, 259, 6, 100]
local instance : NeZero r39.length := ⟨by decide⟩
private def p64 : Round := ⟨r39, [0, 6], 0,
  (.read 1 5 (.read 5 8 (.either 6 1 true 8 true (.plain 416 true) (.plain 38 true)) (.either 6 1 false 8 true (.plain 94 false) (.plain 38 true))) (.read 5 8 (.either 6 1 true 8 false (.plain 416 true) (.plain 472 false)) (.either 6 1 false 8 false (.plain 94 false) (.plain 472 false))))⟩
private def p65 : Round := ⟨r39, [7, 1], 7,
  (.read 6 8 (.read 5 8 (.either 1 5 true 6 true (.plain 344 true) (.plain 289 true)) (.either 1 5 true 6 false (.plain 344 true) (.plain 94 false))) (.read 5 8 (.either 1 5 false 6 true (.plain 39 false) (.plain 289 true)) (.either 1 5 false 6 false (.plain 39 false) (.plain 94 false))))⟩
private def p66 : Round := ⟨r39, [2, 8], 2,
  (.read 1 5 (.read 1 6 (.either 8 5 true 6 true (.plain 90 true) (.plain 35 true)) (.either 8 5 false 6 true (.plain 417 false) (.plain 35 true))) (.read 1 6 (.either 8 5 true 6 false (.plain 90 true) (.plain 472 false)) (.either 8 5 false 6 false (.plain 417 false) (.plain 472 false))))⟩
private def p67 : Round := ⟨r39, [6, 1, 8], 6,
  (.read 2 7 (.either 1 5 true 7 false (.either 8 2 false 5 true (.twin 286 165) (.plain 156 true)) (.twin 410 165)) (.either 1 5 false 7 true (.either 8 2 true 5 false (.twin 282 161) (.plain 291 false)) (.twin 282 37)))⟩
private def r42 : List Nat := [84, 224, 385, 160, 129, 266, 259, 30, 100]
local instance : NeZero r42.length := ⟨by decide⟩
private def p68 : Round := ⟨r42, [0, 2, 6], 0,
  (.read 5 8 (.read 4 7 (.either 2 7 false 8 false (.plain 244 false) (.either 6 1 true 8 false (.plain 416 true) (.twin 480 286))) (.either 2 7 true 8 false (.plain 266 true) (.either 6 1 true 8 false (.plain 416 true) (.twin 480 286)))) (.read 4 7 (.either 2 7 false 8 true (.plain 244 false) (.either 6 1 false 8 true (.plain 94 false) (.twin 224 30))) (.either 2 7 true 8 true (.plain 266 true) (.either 6 1 false 8 true (.plain 94 false) (.twin 224 30)))))⟩
private def p69 : Round := ⟨r42, [1, 5, 6], 1,
  (.read 2 8 (.read 3 7 (.either 5 3 false 8 false (.twin 393 124) (.either 6 0 true 8 false (.plain 284 true) (.twin 417 348))) (.either 5 3 true 8 false (.twin 385 116) (.either 6 0 true 8 false (.plain 284 true) (.twin 417 348)))) (.read 3 7 (.either 5 3 false 8 true (.twin 393 124) (.either 6 0 false 8 true (.plain 225 false) (.twin 161 92))) (.either 5 3 true 8 true (.twin 385 116) (.either 6 0 false 8 true (.plain 225 false) (.twin 161 92)))))⟩
private def p70 : Round := ⟨r42, [2, 0, 8], 2,
  (.read 1 6 (.read 4 7 (.either 0 4 false 6 false (.twin 283 240) (.either 8 5 true 6 false (.plain 90 true) (.twin 346 225))) (.either 0 4 true 6 false (.twin 267 224) (.either 8 5 true 6 false (.plain 90 true) (.twin 346 225)))) (.read 4 7 (.either 0 4 false 6 true (.twin 283 240) (.either 8 5 false 6 true (.plain 417 false) (.twin 282 161))) (.either 0 4 true 6 true (.twin 267 224) (.either 8 5 false 6 true (.plain 417 false) (.twin 282 161)))))⟩
private def p71 : Round := ⟨r42, [5, 1, 8], 5,
  (.read 3 7 (.read 0 6 (.either 1 6 false 7 false (.either 8 2 true 6 false (.plain 193 true) (.twin 449 94)) (.plain 395 false)) (.either 1 6 true 7 false (.either 8 2 false 6 true (.plain 286 false) (.twin 385 30)) (.plain 395 false))) (.read 0 6 (.either 1 6 false 7 true (.either 8 2 true 6 false (.plain 193 true) (.twin 449 94)) (.plain 84 true)) (.either 1 6 true 7 true (.either 8 2 false 6 true (.plain 286 false) (.twin 385 30)) (.plain 84 true))))⟩
private def r44 : List Nat := [92, 96, 257, 161, 161, 282, 259, 24, 100]
local instance : NeZero r44.length := ⟨by decide⟩
private def p72 : Round := ⟨r44, [7, 3], 7,
  (.read 0 4 (.read 4 5 (.either 3 0 false 5 false (.plain 283 false) (.plain 124 false)) (.either 3 0 false 5 true (.plain 283 false) (.plain 259 true))) (.read 4 5 (.either 3 0 true 5 false (.plain 100 true) (.plain 124 false)) (.either 3 0 true 5 true (.plain 100 true) (.plain 259 true))))⟩
private def p73 : Round := ⟨r44, [6, 8], 6,
  (.read 1 5 (.read 0 2 (.either 8 2 false 5 false (.twin 286 165) (.plain 419 false)) (.either 8 2 true 5 false (.twin 282 161) (.plain 419 false))) (.read 0 2 (.either 8 2 false 5 true (.twin 286 165) (.plain 28 true)) (.either 8 2 true 5 true (.twin 282 161) (.plain 28 true))))⟩
private def p74 : Round := ⟨r44, [7, 4], 7,
  (.read 0 3 (.read 3 5 (.either 4 0 false 5 false (.plain 283 false) (.plain 124 false)) (.either 4 0 false 5 true (.plain 283 false) (.plain 259 true))) (.read 3 5 (.either 4 0 true 5 false (.plain 100 true) (.plain 124 false)) (.either 4 0 true 5 true (.plain 100 true) (.plain 259 true))))⟩
private def r45 : List Nat := [92, 96, 257, 161, 161, 282, 3, 24, 36]
local instance : NeZero r45.length := ⟨by decide⟩
private def p75 : Round := ⟨r45, [7, 4], 7,
  (.read 0 3 (.read 3 5 (.either 4 0 false 5 false (.plain 283 false) (.plain 124 false)) (.either 4 0 false 5 true (.plain 283 false) (.plain 259 true))) (.read 3 5 (.either 4 0 true 5 false (.plain 100 true) (.plain 124 false)) (.either 4 0 true 5 true (.plain 100 true) (.plain 259 true))))⟩
private def p76 : Round := ⟨r45, [7, 3], 7,
  (.read 0 4 (.read 4 5 (.either 3 0 false 5 false (.plain 283 false) (.plain 124 false)) (.either 3 0 false 5 true (.plain 283 false) (.plain 259 true))) (.read 4 5 (.either 3 0 true 5 false (.plain 100 true) (.plain 124 false)) (.either 3 0 true 5 true (.plain 100 true) (.plain 259 true))))⟩
private def r51 : List Nat := [92, 224, 385, 33, 33, 282, 3, 6, 36]
local instance : NeZero r51.length := ⟨by decide⟩
private def p77 : Round := ⟨r51, [7, 1], 7,
  (.read 5 8 (.read 0 2 (.either 1 5 false 6 true (.plain 39 false) (.plain 289 true)) (.either 1 5 true 6 true (.plain 344 true) (.plain 289 true))) (.read 0 2 (.either 1 5 false 6 false (.plain 39 false) (.plain 94 false)) (.either 1 5 true 6 false (.plain 344 true) (.plain 94 false))))⟩
private def p78 : Round := ⟨r51, [7, 2], 7,
  (.read 0 6 (.read 1 5 (.either 2 0 false 8 true (.plain 39 false) (.plain 97 true)) (.either 2 0 true 8 true (.plain 344 true) (.plain 97 true))) (.read 1 5 (.either 2 0 false 8 false (.plain 39 false) (.plain 286 false)) (.either 2 0 true 8 false (.plain 344 true) (.plain 286 false))))⟩
private def r53 : List Nat := [92, 224, 385, 161, 161, 282, 3, 30, 36]
local instance : NeZero r53.length := ⟨by decide⟩
private def p79 : Round := ⟨r53, [7, 2], 7,
  (.read 0 6 (.either 2 0 false 8 true (.win 101) (.win 97)) (.either 2 0 true 8 false (.win 282) (.win 286)))⟩
private def p80 : Round := ⟨r53, [7, 3], 7,
  (.read 0 4 (.read 4 5 (.either 3 0 false 5 false (.win 283) (.win 124)) (.either 3 0 false 5 true (.win 283) (.win 259))) (.read 4 5 (.either 3 0 true 5 false (.win 100) (.win 124)) (.either 3 0 true 5 true (.win 100) (.win 259))))⟩
private def p81 : Round := ⟨r53, [7, 1], 7,
  (.read 5 8 (.either 1 5 false 6 true (.win 291) (.win 289)) (.either 1 5 true 6 false (.win 92) (.win 94)))⟩
private def p82 : Round := ⟨r53, [7, 4], 7,
  (.read 0 3 (.read 3 5 (.either 4 0 false 5 false (.win 283) (.win 124)) (.either 4 0 false 5 true (.win 283) (.win 259))) (.read 3 5 (.either 4 0 true 5 false (.win 100) (.win 124)) (.either 4 0 true 5 true (.win 100) (.win 259))))⟩
private def r54 : List Nat := [216, 480, 480, 289, 289, 30, 7, 7, 30]
local instance : NeZero r54.length := ⟨by decide⟩
private def p83 : Round := ⟨r54, [8, 3], 8,
  (.read 0 4 (.either 3 0 false 5 true (.win 31) (.win 23)) (.either 3 0 true 5 false (.win 224) (.win 232)))⟩
private def p84 : Round := ⟨r54, [2, 7], 2,
  (.read 0 6 (.either 7 0 false 1 true (.win 481) (.win 353)) (.either 7 0 true 1 false (.win 26) (.win 154)))⟩
private def p85 : Round := ⟨r54, [1, 7], 1,
  (.read 0 6 (.either 7 0 false 2 true (.win 481) (.win 353)) (.either 7 0 true 2 false (.win 28) (.win 156)))⟩
private def p86 : Round := ⟨r54, [5, 4], 5,
  (.read 0 3 (.either 4 0 false 8 true (.win 31) (.win 15)) (.either 4 0 true 8 false (.win 448) (.win 464)))⟩
private def p87 : Round := ⟨r54, [2, 6], 2,
  (.read 0 7 (.either 6 0 false 1 true (.win 481) (.win 417)) (.either 6 0 true 1 false (.win 26) (.win 90)))⟩
private def p88 : Round := ⟨r54, [8, 4], 8,
  (.read 0 3 (.either 4 0 false 5 true (.win 31) (.win 15)) (.either 4 0 true 5 false (.win 224) (.win 240)))⟩
private def p89 : Round := ⟨r54, [1, 6], 1,
  (.read 0 7 (.either 6 0 false 2 true (.win 481) (.win 417)) (.either 6 0 true 2 false (.win 28) (.win 92)))⟩
private def p90 : Round := ⟨r54, [5, 3], 5,
  (.read 0 4 (.either 3 0 false 8 true (.win 31) (.win 23)) (.either 3 0 true 8 false (.win 448) (.win 456)))⟩
private def p91 : Round := ⟨r54, [1, 5, 8], 1,
  (.same 5 3 4 (.one 8 2 true (.win 248)) (.one 8 2 false (.win 261)))⟩
private def p92 : Round := ⟨r54, [2, 5, 8], 2,
  (.same 5 3 4 (.one 8 1 true (.win 248)) (.one 8 1 false (.win 259)))⟩
private def p93 : Round := ⟨r54, [5, 1, 2], 5,
  (.same 1 6 7 (.one 2 8 true (.win 218)) (.one 2 8 false (.win 261)))⟩
private def p94 : Round := ⟨r54, [8, 1, 2], 8,
  (.same 1 6 7 (.one 2 5 true (.win 218)) (.one 2 5 false (.win 37)))⟩
private def r55 : List Nat := [216, 448, 480, 289, 289, 28, 7, 7, 30]
local instance : NeZero r55.length := ⟨by decide⟩
private def p95 : Round := ⟨r55, [8, 3], 8,
  (.read 0 4 (.either 3 0 false 5 true (.win 31) (.win 23)) (.either 3 0 true 5 false (.win 224) (.win 232)))⟩
private def p96 : Round := ⟨r55, [2, 7], 2,
  (.read 0 6 (.either 7 0 false 1 true (.win 481) (.win 353)) (.either 7 0 true 1 false (.win 26) (.win 154)))⟩
private def p97 : Round := ⟨r55, [2, 6], 2,
  (.read 0 7 (.either 6 0 false 1 true (.win 481) (.win 417)) (.either 6 0 true 1 false (.win 26) (.win 90)))⟩
private def p98 : Round := ⟨r55, [8, 4], 8,
  (.read 0 3 (.either 4 0 false 5 true (.win 31) (.win 15)) (.either 4 0 true 5 false (.win 224) (.win 240)))⟩
private def p99 : Round := ⟨r55, [2, 8], 2,
  (.same 8 3 4 (.win 472) (.win 35))⟩
private def r56 : List Nat := [216, 448, 448, 289, 289, 24, 7, 7, 30]
local instance : NeZero r56.length := ⟨by decide⟩
private def p100 : Round := ⟨r56, [5, 4], 5,
  (.read 3 8 (.read 0 3 (.either 4 0 false 8 false (.plain 31 false) (.plain 472 false)) (.either 4 0 true 8 false (.plain 448 true) (.plain 472 false))) (.read 0 3 (.either 4 0 false 8 true (.plain 31 false) (.plain 7 true)) (.either 4 0 true 8 true (.plain 448 true) (.plain 7 true))))⟩
private def p101 : Round := ⟨r56, [5, 3], 5,
  (.read 4 8 (.read 0 4 (.either 3 0 false 8 false (.plain 31 false) (.plain 472 false)) (.either 3 0 true 8 false (.plain 448 true) (.plain 472 false))) (.read 0 4 (.either 3 0 false 8 true (.plain 31 false) (.plain 7 true)) (.either 3 0 true 8 true (.plain 448 true) (.plain 7 true))))⟩
private def r57 : List Nat := [216, 448, 480, 257, 289, 20, 7, 7, 30]
local instance : NeZero r57.length := ⟨by decide⟩
private def p102 : Round := ⟨r57, [2, 7], 2,
  (.read 0 6 (.either 7 0 false 1 true (.win 481) (.win 353)) (.either 7 0 true 1 false (.win 26) (.win 154)))⟩
private def p103 : Round := ⟨r57, [2, 6], 2,
  (.read 0 7 (.either 6 0 false 1 true (.win 481) (.win 417)) (.either 6 0 true 1 false (.win 26) (.win 90)))⟩
private def r60 : List Nat := [216, 480, 480, 257, 289, 22, 7, 7, 30]
local instance : NeZero r60.length := ⟨by decide⟩
private def p104 : Round := ⟨r60, [2, 7], 2,
  (.read 0 6 (.either 7 0 false 1 true (.win 481) (.win 353)) (.either 7 0 true 1 false (.win 26) (.win 154)))⟩
private def p105 : Round := ⟨r60, [1, 7], 1,
  (.read 0 6 (.either 7 0 false 2 true (.win 481) (.win 353)) (.either 7 0 true 2 false (.win 28) (.win 156)))⟩
private def p106 : Round := ⟨r60, [2, 6], 2,
  (.read 0 7 (.either 6 0 false 1 true (.win 481) (.win 417)) (.either 6 0 true 1 false (.win 26) (.win 90)))⟩
private def p107 : Round := ⟨r60, [1, 6], 1,
  (.read 0 7 (.either 6 0 false 2 true (.win 481) (.win 417)) (.either 6 0 true 2 false (.win 28) (.win 92)))⟩
private def p108 : Round := ⟨r60, [5, 1, 2], 5,
  (.read 0 6 (.one 1 7 true (.one 2 7 true (.plain 321 true))) (.one 1 7 false (.one 2 7 false (.plain 158 false))))⟩
private def r63 : List Nat := [216, 416, 352, 257, 33, 22, 5, 3, 14]
local instance : NeZero r63.length := ⟨by decide⟩
private def p109 : Round := ⟨r63, [1, 5, 8], 1,
  (.read 0 4 (.read 0 6 (.either 5 2 true 4 false (.either 8 2 true 3 true (.twin 353 216) (.plain 21 true)) (.read 0 3 (.plain 29 true) (.plain 496 false))) (.either 5 2 false 4 false (.either 8 2 false 3 true (.twin 293 156) (.plain 21 true)) (.read 0 3 (.plain 29 true) (.plain 496 false)))) (.read 0 6 (.either 5 2 true 4 true (.either 8 2 true 3 false (.twin 353 216) (.plain 488 false)) (.read 0 3 (.plain 13 true) (.plain 480 false))) (.either 5 2 false 4 true (.either 8 2 false 3 false (.twin 293 156) (.plain 488 false)) (.read 0 3 (.plain 13 true) (.plain 480 false)))))⟩
private def p110 : Round := ⟨r63, [2, 5, 8], 2,
  (.read 0 4 (.read 0 6 (.either 5 1 false 4 false (.either 8 1 false 3 true (.plain 355 false) (.plain 19 true)) (.read 0 3 (.plain 27 true) (.plain 496 false))) (.either 5 1 true 4 false (.either 8 1 true 3 true (.plain 152 true) (.plain 19 true)) (.read 0 3 (.plain 27 true) (.plain 496 false)))) (.read 0 6 (.either 5 1 false 4 true (.either 8 1 false 3 false (.plain 355 false) (.plain 488 false)) (.read 0 3 (.plain 11 true) (.plain 480 false))) (.either 5 1 true 4 true (.either 8 1 true 3 false (.plain 152 true) (.plain 488 false)) (.read 0 3 (.plain 11 true) (.plain 480 false)))))⟩
private def p111 : Round := ⟨r63, [5, 1, 2], 5,
  (.read 0 4 (.read 0 7 (.either 1 7 false 8 false (.read 0 6 (.plain 449 true) (.plain 158 false)) (.either 2 6 true 8 false (.plain 385 true) (.plain 279 false))) (.either 1 7 true 8 false (.read 0 6 (.plain 321 true) (.plain 30 false)) (.either 2 6 false 8 false (.plain 94 false) (.plain 279 false)))) (.read 0 7 (.either 1 7 false 8 true (.read 0 6 (.plain 449 true) (.plain 158 false)) (.either 2 6 true 8 true (.plain 385 true) (.plain 200 true))) (.either 1 7 true 8 true (.read 0 6 (.plain 321 true) (.plain 30 false)) (.either 2 6 false 8 true (.plain 94 false) (.plain 200 true)))))⟩
private def p112 : Round := ⟨r63, [8, 1, 2], 8,
  (.read 0 3 (.read 0 7 (.either 1 5 false 7 false (.either 2 5 false 6 true (.plain 47 false) (.plain 161 true)) (.read 0 6 (.plain 225 true) (.plain 158 false))) (.either 1 5 false 7 true (.either 2 5 false 6 false (.plain 47 false) (.plain 94 false)) (.read 0 6 (.plain 97 true) (.plain 30 false)))) (.read 0 7 (.either 1 5 true 7 false (.either 2 5 true 6 true (.plain 208 true) (.plain 161 true)) (.read 0 6 (.plain 225 true) (.plain 158 false))) (.either 1 5 true 7 true (.either 2 5 true 6 false (.plain 208 true) (.plain 94 false)) (.read 0 6 (.plain 97 true) (.plain 30 false)))))⟩
private def r64 : List Nat := [216, 480, 480, 257, 33, 22, 7, 7, 14]
local instance : NeZero r64.length := ⟨by decide⟩
private def p113 : Round := ⟨r64, [2, 7], 2,
  (.read 0 6 (.either 7 0 false 1 true (.win 481) (.win 353)) (.either 7 0 true 1 false (.win 26) (.win 154)))⟩
private def p114 : Round := ⟨r64, [1, 5], 1,
  (.read 3 8 (.either 5 2 true 4 false (.win 472) (.win 504)) (.either 5 2 false 4 true (.win 37) (.win 5)))⟩
private def p115 : Round := ⟨r64, [1, 8], 1,
  (.read 4 5 (.either 8 2 true 3 false (.win 248) (.win 504)) (.either 8 2 false 3 true (.win 261) (.win 5)))⟩
private def p116 : Round := ⟨r64, [1, 7], 1,
  (.read 0 6 (.either 7 0 false 2 true (.win 481) (.win 353)) (.either 7 0 true 2 false (.win 28) (.win 156)))⟩
private def p117 : Round := ⟨r64, [2, 6], 2,
  (.read 0 7 (.either 6 0 false 1 true (.win 481) (.win 417)) (.either 6 0 true 1 false (.win 26) (.win 90)))⟩
private def p118 : Round := ⟨r64, [1, 6], 1,
  (.read 0 7 (.either 6 0 false 2 true (.win 481) (.win 417)) (.either 6 0 true 2 false (.win 28) (.win 92)))⟩
private def p119 : Round := ⟨r64, [2, 5], 2,
  (.read 3 8 (.either 5 1 true 4 false (.win 472) (.win 504)) (.either 5 1 false 4 true (.win 35) (.win 3)))⟩
private def p120 : Round := ⟨r64, [2, 8], 2,
  (.read 4 5 (.either 8 1 true 3 false (.win 248) (.win 504)) (.either 8 1 false 3 true (.win 259) (.win 3)))⟩
private def r65 : List Nat := [88, 448, 224, 385, 161, 276, 7, 30, 42]
local instance : NeZero r65.length := ⟨by decide⟩
private def p121 : Round := ⟨r65, [7, 2], 7,
  (.read 3 8 (.read 0 3 (.either 2 5 false 6 false (.win 47) (.win 348)) (.either 2 5 true 6 false (.win 336) (.win 348))) (.read 0 3 (.either 2 5 false 6 true (.win 47) (.win 35)) (.either 2 5 true 6 true (.win 336) (.win 35))))⟩
private def p122 : Round := ⟨r65, [7, 3], 7,
  (.read 2 6 (.read 2 5 (.either 3 0 false 8 false (.win 47) (.win 348)) (.either 3 0 true 8 false (.win 336) (.win 348))) (.read 2 5 (.either 3 0 false 8 true (.win 47) (.win 35)) (.either 3 0 true 8 true (.win 336) (.win 35))))⟩
private def p123 : Round := ⟨r65, [7, 1], 7,
  (.read 0 4 (.read 4 5 (.either 1 6 false 8 false (.win 122) (.win 279)) (.either 1 6 true 8 false (.win 261) (.win 279))) (.read 4 5 (.either 1 6 false 8 true (.win 122) (.win 104)) (.either 1 6 true 8 true (.win 261) (.win 104))))⟩
private def p124 : Round := ⟨r65, [7, 4], 7,
  (.read 1 8 (.read 1 6 (.either 4 0 false 5 false (.win 279) (.win 122)) (.either 4 0 false 5 true (.win 279) (.win 261))) (.read 1 6 (.either 4 0 true 5 false (.win 104) (.win 122)) (.either 4 0 true 5 true (.win 104) (.win 261))))⟩
private def r66 : List Nat := [88, 320, 224, 385, 161, 276, 7, 28, 42]
local instance : NeZero r66.length := ⟨by decide⟩
private def p125 : Round := ⟨r66, [1, 8], 1,
  (.read 0 6 (.read 2 6 (.either 8 3 false 5 false (.plain 348 false) (.plain 481 false)) (.either 8 3 true 5 false (.plain 161 true) (.plain 481 false))) (.read 2 6 (.either 8 3 false 5 true (.plain 348 false) (.plain 28 true)) (.either 8 3 true 5 true (.plain 161 true) (.plain 28 true))))⟩
private def p126 : Round := ⟨r66, [1, 6], 1,
  (.read 5 8 (.read 3 8 (.either 6 0 false 2 false (.plain 481 false) (.plain 348 false)) (.either 6 0 false 2 true (.plain 481 false) (.plain 161 true))) (.read 3 8 (.either 6 0 true 2 false (.plain 28 true) (.plain 348 false)) (.either 6 0 true 2 true (.plain 28 true) (.plain 161 true))))⟩
private def r67 : List Nat := [88, 320, 224, 385, 33, 276, 7, 12, 42]
local instance : NeZero r67.length := ⟨by decide⟩
private def p127 : Round := ⟨r67, [4, 0], 4,
  (.read 5 8 (.read 2 5 (.either 0 3 false 6 false (.plain 47 false) (.plain 481 false)) (.either 0 3 true 6 false (.plain 448 true) (.plain 481 false))) (.read 2 5 (.either 0 3 false 6 true (.plain 47 false) (.plain 14 true)) (.either 0 3 true 6 true (.plain 448 true) (.plain 14 true))))⟩
private def p128 : Round := ⟨r67, [7, 2], 7,
  (.read 3 8 (.read 0 3 (.either 2 5 false 6 false (.plain 47 false) (.plain 348 false)) (.either 2 5 true 6 false (.plain 336 true) (.plain 348 false))) (.read 0 3 (.either 2 5 false 6 true (.plain 47 false) (.plain 35 true)) (.either 2 5 true 6 true (.plain 336 true) (.plain 35 true))))⟩
private def p129 : Round := ⟨r67, [7, 3], 7,
  (.read 2 6 (.read 2 5 (.either 3 0 false 8 false (.plain 47 false) (.plain 348 false)) (.either 3 0 true 8 false (.plain 336 true) (.plain 348 false))) (.read 2 5 (.either 3 0 false 8 true (.plain 47 false) (.plain 35 true)) (.either 3 0 true 8 true (.plain 336 true) (.plain 35 true))))⟩
private def p130 : Round := ⟨r67, [1, 8], 1,
  (.read 0 6 (.read 2 6 (.either 8 3 false 5 false (.plain 348 false) (.plain 481 false)) (.either 8 3 true 5 false (.plain 161 true) (.plain 481 false))) (.read 2 6 (.either 8 3 false 5 true (.plain 348 false) (.plain 28 true)) (.either 8 3 true 5 true (.plain 161 true) (.plain 28 true))))⟩
private def p131 : Round := ⟨r67, [4, 5], 4,
  (.read 0 6 (.read 0 3 (.either 5 2 false 8 false (.plain 47 false) (.plain 481 false)) (.either 5 2 true 8 false (.plain 448 true) (.plain 481 false))) (.read 0 3 (.either 5 2 false 8 true (.plain 47 false) (.plain 14 true)) (.either 5 2 true 8 true (.plain 448 true) (.plain 14 true))))⟩
private def p132 : Round := ⟨r67, [1, 6], 1,
  (.read 5 8 (.read 3 8 (.either 6 0 false 2 false (.plain 481 false) (.plain 348 false)) (.either 6 0 false 2 true (.plain 481 false) (.plain 161 true))) (.read 3 8 (.either 6 0 true 2 false (.plain 28 true) (.plain 348 false)) (.either 6 0 true 2 true (.plain 28 true) (.plain 161 true))))⟩

def rounds : List Round := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43, p44, p45, p46, p47, p48, p49, p50, p51, p52, p53, p54, p55, p56, p57, p58, p59, p60, p61, p62, p63, p64, p65, p66, p67, p68, p69, p70, p71, p72, p73, p74, p75, p76, p77, p78, p79, p80, p81, p82, p83, p84, p85, p86, p87, p88, p89, p90, p91, p92, p93, p94, p95, p96, p97, p98, p99, p100, p101, p102, p103, p104, p105, p106, p107, p108, p109, p110, p111, p112, p113, p114, p115, p116, p117, p118, p119, p120, p121, p122, p123, p124, p125, p126, p127, p128, p129, p130, p131, p132]

theorem rounds_ok : rounds.all Round.ok = true := by decide +kernel

end Erdos151.Order67.Master.PairGame
