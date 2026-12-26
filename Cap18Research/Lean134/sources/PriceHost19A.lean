import PriceBasis19

/-!
# Universal row checks for the order-19 support and length blocks
No ambient data are assumed. Both statuses, all marked and bare degrees
and all possible contacts into the active set are covered by everyRowAt.
-/

namespace Erdos151.Cap18.Q19

set_option maxRecDepth 10000
set_option maxHeartbeats 0


private def part (p : Block) (i : Nat) : Bool :=
  (List.range 4).all fun j =>
    let m := 4*i+j
    m == 1 || (List.range (19-m)).all fun b =>
      (List.range (b+1)).all fun a =>
        (List.range (m+1)).all fun q =>
          p.check ⟨m,b,a,q,false⟩ && (q < 8 || p.check ⟨m,b,a,q,true⟩)

private theorem joinParts (p : Block)
    (a : part p 0 = true) (b : part p 1 = true) (c : part p 2 = true)
    (d : part p 3 = true) (e : part p 4 = true) : p.valid = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have cap : m < 19 := List.mem_range.mp hm
  have tot : part p (m / 4) = true := by
    have : m/4=0 ∨ m/4=1 ∨ m/4=2 ∨ m/4=3 ∨ m/4=4 := by omega
    rcases this with h | h | h | h | h
    · rw [h]; exact a
    · rw [h]; exact b
    · rw [h]; exact c
    · rw [h]; exact d
    · rw [h]; exact e
  have atM := List.all_eq_true.mp tot (m%4) (List.mem_range.mpr (by omega))
  dsimp only at atM
  rw [show 4*(m/4)+m%4 = m by omega] at atM
  exact atM

def block0 : Block := ⟨0, 0, 1000, 1000, 1000, 0, 3000, 0, 0, 134, 100000, 0, 115, 0, 950000, 0, 50000⟩
private theorem ok0_0 : part block0 0 = true := by decide +kernel
private theorem ok0_1 : part block0 1 = true := by decide +kernel
private theorem ok0_2 : part block0 2 = true := by decide +kernel
private theorem ok0_3 : part block0 3 = true := by decide +kernel
private theorem ok0_4 : part block0 4 = true := by decide +kernel
theorem block0_valid : block0.valid = true :=
  joinParts block0 ok0_0 ok0_1 ok0_2 ok0_3 ok0_4

def block3 : Block := ⟨85, 11, 20025, 3900, 3781, 2925, 248461, 0, 9191, 54, 2279024, 20, 115, 58720954, 0, 4790347, 0⟩
private theorem ok3_0 : part block3 0 = true := by decide +kernel
private theorem ok3_1 : part block3 1 = true := by decide +kernel
private theorem ok3_2 : part block3 2 = true := by decide +kernel
private theorem ok3_3 : part block3 3 = true := by decide +kernel
private theorem ok3_4 : part block3 4 = true := by decide +kernel
theorem block3_valid : block3.valid = true :=
  joinParts block3 ok3_0 ok3_1 ok3_2 ok3_3 ok3_4

def block6 : Block := ⟨85, 8, 19767, 4316, 3326, 3237, 252096, 146, 0, 58, 2219210, 20, 98, 59004614, 0, 4639382, 0⟩
private theorem ok6_0 : part block6 0 = true := by decide +kernel
private theorem ok6_1 : part block6 1 = true := by decide +kernel
private theorem ok6_2 : part block6 2 = true := by decide +kernel
private theorem ok6_3 : part block6 3 = true := by decide +kernel
private theorem ok6_4 : part block6 4 = true := by decide +kernel
theorem block6_valid : block6.valid = true :=
  joinParts block6 ok6_0 ok6_1 ok6_2 ok6_3 ok6_4

def block9 : Block := ⟨90, 7, 19523, 4881, 6247, 879, 255946, 1661, 0, 70, 2111390, 6, 19, 71734931, 0, 4184637, 0⟩
private theorem ok9_0 : part block9 0 = true := by decide +kernel
private theorem ok9_1 : part block9 1 = true := by decide +kernel
private theorem ok9_2 : part block9 2 = true := by decide +kernel
private theorem ok9_3 : part block9 3 = true := by decide +kernel
private theorem ok9_4 : part block9 4 = true := by decide +kernel
theorem block9_valid : block9.valid = true :=
  joinParts block9 ok9_0 ok9_1 ok9_2 ok9_3 ok9_4

def block12 : Block := ⟨85, 6, 76893, 8494, 7245, 0, 372133, 111721, 0, 68, 2002142, 22, 90, 65575991, 0, 4538352, 0⟩
private theorem ok12_0 : part block12 0 = true := by decide +kernel
private theorem ok12_1 : part block12 1 = true := by decide +kernel
private theorem ok12_2 : part block12 2 = true := by decide +kernel
private theorem ok12_3 : part block12 3 = true := by decide +kernel
private theorem ok12_4 : part block12 4 = true := by decide +kernel
theorem block12_valid : block12.valid = true :=
  joinParts block12 ok12_0 ok12_1 ok12_2 ok12_3 ok12_4

def block15 : Block := ⟨88, 4, 13200, 6325, 4744, 1581, 265650, 75350, 0, 118, 1070300, 8, 22, 65149350, 0, 3916444, 0⟩
private theorem ok15_0 : part block15 0 = true := by decide +kernel
private theorem ok15_1 : part block15 1 = true := by decide +kernel
private theorem ok15_2 : part block15 2 = true := by decide +kernel
private theorem ok15_3 : part block15 3 = true := by decide +kernel
private theorem ok15_4 : part block15 4 = true := by decide +kernel
theorem block15_valid : block15.valid = true :=
  joinParts block15 ok15_0 ok15_1 ok15_2 ok15_3 ok15_4

def block18 : Block := ⟨82, 19, 200000, 11994, 5875, 0, 548772, 254309, 0, 50, 2188846, 19, 96, 82148354, 0, 5405401, 0⟩
private theorem ok18_0 : part block18 0 = true := by decide +kernel
private theorem ok18_1 : part block18 1 = true := by decide +kernel
private theorem ok18_2 : part block18 2 = true := by decide +kernel
private theorem ok18_3 : part block18 3 = true := by decide +kernel
private theorem ok18_4 : part block18 4 = true := by decide +kernel
theorem block18_valid : block18.valid = true :=
  joinParts block18 ok18_0 ok18_1 ok18_2 ok18_3 ok18_4

def block21 : Block := ⟨88, 4, 169714, 18229, 15400, 0, 546857, 251429, 0, 82, 2196246, 20, 65, 60869372, 0, 4259792, 0⟩
private theorem ok21_0 : part block21 0 = true := by decide +kernel
private theorem ok21_1 : part block21 1 = true := by decide +kernel
private theorem ok21_2 : part block21 2 = true := by decide +kernel
private theorem ok21_3 : part block21 3 = true := by decide +kernel
private theorem ok21_4 : part block21 4 = true := by decide +kernel
theorem block21_valid : block21.valid = true :=
  joinParts block21 ok21_0 ok21_1 ok21_2 ok21_3 ok21_4

end Erdos151.Cap18.Q19
