import order67_lean.master.OrbitGame

/-! One winning game per orbit of the ten-link clauses. -/
namespace Erdos151.Order67.Master.StarGame
set_option maxHeartbeats 0
set_option maxRecDepth 10000

private def r0 : List Nat := [184, 448, 448, 769, 769, 321, 550, 519, 62, 216]
local instance : NeZero r0.length := ⟨by decide⟩
private def d0 : Round := ⟨r0, [0, 3], 0,
  (.read 4 9 (.read 4 8 (.either 3 8 false 9 false (.win 472) (.win 574)) (.either 3 8 true 9 false (.win 550) (.win 574))) (.read 4 8 (.either 3 8 false 9 true (.win 472) (.win 448)) (.either 3 8 true 9 true (.win 550) (.win 448))))⟩
private theorem win0 : d0.ok = true := by decide +kernel

private def r1 : List Nat := [184, 448, 448, 769, 769, 65, 550, 519, 30, 216]
local instance : NeZero r1.length := ⟨by decide⟩
private def d1 : Round := ⟨r1, [0, 7], 0,
  (.read 6 9 (.one 7 9 false (.win 960)) (.one 7 9 true (.win 62)))⟩
private theorem win1 : d1.ok = true := by decide +kernel

private def r2 : List Nat := [88, 448, 896, 417, 417, 536, 515, 30, 30, 100]
local instance : NeZero r2.length := ⟨by decide⟩
private def d2 : Round := ⟨r2, [0, 3], 3,
  (.read 2 9 (.either 0 4 false 6 true (.win 535) (.win 534)) (.either 0 4 true 6 false (.win 480) (.win 481)))⟩
private theorem win2 : d2.ok = true := by decide +kernel

private def r3 : List Nat := [88, 448, 896, 289, 417, 536, 515, 22, 30, 100]
local instance : NeZero r3.length := ⟨by decide⟩
private def d3 : Round := ⟨r3, [0, 4], 4,
  (.read 2 9 (.either 0 3 false 6 true (.win 527) (.win 526)) (.either 0 3 true 6 false (.win 480) (.win 481)))⟩
private theorem win3 : d3.ok = true := by decide +kernel

private def r4 : List Nat := [92, 480, 897, 897, 417, 530, 515, 30, 30, 108]
local instance : NeZero r4.length := ⟨by decide⟩
private def d4 : Round := ⟨r4, [0, 2], 0,
  (.read 3 9 (.one 2 9 false (.win 542)) (.one 2 9 true (.win 480)))⟩
private theorem win4 : d4.ok = true := by decide +kernel

private def r5 : List Nat := [600, 224, 896, 417, 417, 538, 259, 30, 92, 37]
local instance : NeZero r5.length := ⟨by decide⟩
private def d5 : Round := ⟨r5, [0, 6], 0,
  (.read 2 9 (.either 6 1 false 8 true (.win 606) (.win 542)) (.either 6 1 true 8 false (.win 416) (.win 480)))⟩
private theorem win5 : d5.ok = true := by decide +kernel

private def r6 : List Nat := [592, 224, 896, 416, 417, 538, 259, 30, 92, 37]
local instance : NeZero r6.length := ⟨by decide⟩
private def d6 : Round := ⟨r6, [4, 5], 4,
  (.read 6 8 (.one 5 9 false (.win 992)) (.one 5 9 true (.win 15)))⟩
private theorem win6 : d6.ok = true := by decide +kernel

private def r7 : List Nat := [592, 224, 896, 384, 417, 530, 259, 30, 92, 37]
local instance : NeZero r7.length := ⟨by decide⟩
private def d7 : Round := ⟨r7, [1, 7], 7,
  (.read 2 9 (.either 1 5 true 6 false (.win 604) (.win 606)) (.either 1 5 false 6 true (.win 291) (.win 289)))⟩
private theorem win7 : d7.ok = true := by decide +kernel

private def r8 : List Nat := [592, 224, 896, 416, 385, 522, 259, 30, 92, 37]
local instance : NeZero r8.length := ⟨by decide⟩
private def d8 : Round := ⟨r8, [1, 7], 7,
  (.read 2 9 (.either 1 5 true 6 false (.win 604) (.win 606)) (.either 1 5 false 6 true (.win 291) (.win 289)))⟩
private theorem win8 : d8.ok = true := by decide +kernel

private def r9 : List Nat := [592, 224, 896, 288, 417, 538, 259, 22, 92, 37]
local instance : NeZero r9.length := ⟨by decide⟩
private def d9 : Round := ⟨r9, [1, 5], 5,
  (.read 2 9 (.either 1 6 false 7 true (.win 606) (.win 604)) (.either 1 6 true 7 false (.win 385) (.win 387)))⟩
private theorem win9 : d9.ok = true := by decide +kernel

private def r10 : List Nat := [592, 224, 896, 416, 289, 538, 259, 14, 92, 37]
local instance : NeZero r10.length := ⟨by decide⟩
private def d10 : Round := ⟨r10, [1, 5], 5,
  (.read 2 9 (.either 1 6 false 7 true (.win 606) (.win 604)) (.either 1 6 true 7 false (.win 385) (.win 387)))⟩
private theorem win10 : d10.ok = true := by decide +kernel

private def r11 : List Nat := [592, 224, 896, 896, 417, 530, 259, 30, 92, 45]
local instance : NeZero r11.length := ⟨by decide⟩
private def d11 : Round := ⟨r11, [4, 7], 4,
  (.read 0 9 (.one 7 1 false (.win 899)) (.one 7 1 true (.win 108)))⟩
private theorem win11 : d11.ok = true := by decide +kernel

private def r12 : List Nat := [592, 224, 768, 896, 417, 530, 259, 26, 92, 45]
local instance : NeZero r12.length := ⟨by decide⟩
private def d12 : Round := ⟨r12, [0, 4], 4,
  (.read 1 7 (.read 3 7 (.either 0 6 false 9 false (.win 237) (.win 899)) (.either 0 6 true 9 false (.win 770) (.win 899))) (.read 3 7 (.either 0 6 false 9 true (.win 237) (.win 108)) (.either 0 6 true 9 true (.win 770) (.win 108))))⟩
private theorem win12 : d12.ok = true := by decide +kernel

private def r13 : List Nat := [592, 224, 896, 896, 289, 530, 259, 14, 92, 45]
local instance : NeZero r13.length := ⟨by decide⟩
private def d13 : Round := ⟨r13, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], 9,
  (.read 4 5 (.either 2 7 false 8 true (.either 3 7 false 8 true (.win 252) (.read 1 6 (.read 1 7 (.win 214) (.win 124)) (.read 2 8 (.win 421) (.win 240)))) (.either 3 7 false 8 true (.read 1 6 (.read 1 7 (.win 218) (.win 124)) (.read 3 8 (.win 425) (.win 240))) (.win 240))) (.either 2 7 true 8 false (.either 3 7 true 8 false (.win 259) (.read 1 6 (.read 2 8 (.win 271) (.win 90)) (.read 1 7 (.win 387) (.win 297)))) (.either 3 7 true 8 false (.read 1 6 (.read 3 8 (.win 271) (.win 86)) (.read 1 7 (.win 387) (.win 293))) (.win 271))))⟩
private theorem win13 : d13.ok = true := by decide +kernel

private def r14 : List Nat := [92, 224, 385, 545, 161, 282, 771, 534, 100, 200]
local instance : NeZero r14.length := ⟨by decide⟩
private def d14 : Round := ⟨r14, [0, 2], 0,
  (.read 3 9 (.read 3 5 (.either 2 7 false 8 false (.win 236) (.win 798)) (.either 2 7 true 8 false (.win 786) (.win 798))) (.read 3 5 (.either 2 7 false 8 true (.win 236) (.win 224)) (.either 2 7 true 8 true (.win 786) (.win 224))))⟩
private theorem win14 : d14.ok = true := by decide +kernel

private def r15 : List Nat := [88, 224, 384, 545, 161, 282, 771, 534, 100, 200]
local instance : NeZero r15.length := ⟨by decide⟩
private def d15 : Round := ⟨r15, [1, 7], 7,
  (.read 5 8 (.read 6 8 (.either 1 5 true 6 true (.win 344) (.win 801)) (.either 1 5 false 6 true (.win 551) (.win 801))) (.read 6 8 (.either 1 5 true 6 false (.win 344) (.win 94)) (.either 1 5 false 6 false (.win 551) (.win 94))))⟩
private theorem win15 : d15.ok = true := by decide +kernel

private def r16 : List Nat := [216, 480, 480, 801, 801, 30, 519, 519, 30, 216]
local instance : NeZero r16.length := ⟨by decide⟩
private def d16 : Round := ⟨r16, [0, 3, 4], 0,
  (.same 3 5 8 (.one 4 9 true (.win 488)) (.one 4 9 false (.win 534)))⟩
private theorem win16 : d16.ok = true := by decide +kernel

private def r17 : List Nat := [208, 480, 480, 800, 801, 30, 519, 519, 30, 216]
local instance : NeZero r17.length := ⟨by decide⟩
private def d17 : Round := ⟨r17, [4, 5], 5,
  (.read 3 9 (.one 4 8 true (.win 527)) (.one 4 8 false (.win 464)))⟩
private theorem win17 : d17.ok = true := by decide +kernel

private def r18 : List Nat := [208, 480, 480, 800, 801, 30, 519, 519, 30, 216]
local instance : NeZero r18.length := ⟨by decide⟩
private def d18 : Round := ⟨r18, [0, 1, 2, 3, 5, 6, 7, 8], 1,
  (.same 6 0 9 (.one 7 2 true (.win 865)) (.one 7 2 false (.win 156)))⟩
private theorem win18 : d18.ok = true := by decide +kernel

private def r19 : List Nat := [208, 448, 480, 800, 801, 28, 519, 519, 30, 216]
local instance : NeZero r19.length := ⟨by decide⟩
private def d19 : Round := ⟨r19, [2, 6], 6,
  (.read 1 8 (.one 2 7 true (.win 803)) (.one 2 7 false (.win 156)))⟩
private theorem win19 : d19.ok = true := by decide +kernel

private def r20 : List Nat := [208, 448, 480, 800, 801, 28, 519, 519, 30, 216]
local instance : NeZero r20.length := ⟨by decide⟩
private def d20 : Round := ⟨r20, [4, 8], 4,
  (.read 2 5 (.one 8 3 true (.win 551)) (.one 8 3 false (.win 456)))⟩
private theorem win20 : d20.ok = true := by decide +kernel

private def r21 : List Nat := [208, 448, 480, 768, 801, 20, 519, 519, 30, 216]
local instance : NeZero r21.length := ⟨by decide⟩
private def d21 : Round := ⟨r21, [2, 6], 6,
  (.read 1 8 (.one 2 7 true (.win 803)) (.one 2 7 false (.win 156)))⟩
private theorem win21 : d21.ok = true := by decide +kernel

private def r22 : List Nat := [144, 448, 480, 800, 801, 28, 518, 519, 30, 216]
local instance : NeZero r22.length := ⟨by decide⟩
private def d22 : Round := ⟨r22, [2, 7], 2,
  (.read 6 9 (.one 7 1 true (.win 865)) (.one 7 1 false (.win 154)))⟩
private theorem win22 : d22.ok = true := by decide +kernel

private def r23 : List Nat := [144, 448, 224, 800, 801, 28, 518, 519, 26, 216]
local instance : NeZero r23.length := ⟨by decide⟩
private def d23 : Round := ⟨r23, [1, 7], 7,
  (.read 2 5 (.either 1 6 true 8 false (.win 805) (.win 807)) (.either 1 6 false 8 true (.win 90) (.win 88)))⟩
private theorem win23 : d23.ok = true := by decide +kernel

private def r24 : List Nat := [208, 448, 224, 800, 801, 28, 519, 519, 26, 216]
local instance : NeZero r24.length := ⟨by decide⟩
private def d24 : Round := ⟨r24, [4, 9], 4,
  (.same 9 6 7 (.win 992) (.win 15))⟩
private theorem win24 : d24.ok = true := by decide +kernel

private def r25 : List Nat := [208, 448, 224, 800, 289, 28, 519, 519, 26, 200]
local instance : NeZero r25.length := ⟨by decide⟩
private def d25 : Round := ⟨r25, [0, 6], 6,
  (.read 3 9 (.either 0 4 false 7 true (.win 543) (.win 542)) (.either 0 4 true 7 false (.win 416) (.win 417)))⟩
private theorem win25 : d25.ok = true := by decide +kernel

private def r26 : List Nat := [208, 480, 480, 768, 801, 22, 519, 519, 30, 216]
local instance : NeZero r26.length := ⟨by decide⟩
private def d26 : Round := ⟨r26, [1, 8], 1,
  (.read 4 5 (.one 8 2 true (.win 248)) (.one 8 2 false (.win 773)))⟩
private theorem win26 : d26.ok = true := by decide +kernel

private def r27 : List Nat := [208, 480, 480, 768, 801, 22, 519, 519, 30, 216]
local instance : NeZero r27.length := ⟨by decide⟩
private def d27 : Round := ⟨r27, [4, 8], 4,
  (.same 8 1 2 (.win 775) (.win 232))⟩
private theorem win27 : d27.ok = true := by decide +kernel

private def r28 : List Nat := [208, 480, 480, 800, 289, 30, 519, 519, 30, 200]
local instance : NeZero r28.length := ⟨by decide⟩
private def d28 : Round := ⟨r28, [0, 6], 6,
  (.read 3 9 (.either 0 4 false 7 true (.win 543) (.win 542)) (.either 0 4 true 7 false (.win 416) (.win 417)))⟩
private theorem win28 : d28.ok = true := by decide +kernel

def rounds : List Round := [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28]

theorem rounds_ok : rounds.all Round.ok = true := by
  simp [rounds,win0,win1,win2,win3,win4,win5,win6,win7,win8,win9,win10,win11,win12,win13,win14,win15,win16,win17,win18,win19,win20,win21,win22,win23,win24,win25,win26,win27,win28]

theorem complete : rounds.map (fun d => (d.rows,d.clause)) = tenReps := by rfl

end Erdos151.Order67.Master.StarGame
