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

def block2 : Block := ⟨85, 8, 19252, 4813, 5803, 956, 248645, 7267, 0, 70, 1990087, 0, 20, 69020169, 0, 3921471, 0⟩
private theorem ok2_0 : part block2 0 = true := by decide +kernel
private theorem ok2_1 : part block2 1 = true := by decide +kernel
private theorem ok2_2 : part block2 2 = true := by decide +kernel
private theorem ok2_3 : part block2 3 = true := by decide +kernel
private theorem ok2_4 : part block2 4 = true := by decide +kernel
theorem block2_valid : block2.valid = true :=
  joinParts block2 ok2_0 ok2_1 ok2_2 ok2_3 ok2_4

def block5 : Block := ⟨82, 14, 25079, 3840, 2803, 3687, 256683, 0, 2978, 52, 2192738, 21, 33, 62712825, 0, 4545679, 0⟩
private theorem ok5_0 : part block5 0 = true := by decide +kernel
private theorem ok5_1 : part block5 1 = true := by decide +kernel
private theorem ok5_2 : part block5 2 = true := by decide +kernel
private theorem ok5_3 : part block5 3 = true := by decide +kernel
private theorem ok5_4 : part block5 4 = true := by decide +kernel
theorem block5_valid : block5.valid = true :=
  joinParts block5 ok5_0 ok5_1 ok5_2 ok5_3 ok5_4

def block8 : Block := ⟨90, 7, 16061, 4011, 4043, 2758, 248344, 0, 11309, 59, 2332010, 9, 19, 74119629, 0, 4259479, 0⟩
private theorem ok8_0 : part block8 0 = true := by decide +kernel
private theorem ok8_1 : part block8 1 = true := by decide +kernel
private theorem ok8_2 : part block8 2 = true := by decide +kernel
private theorem ok8_3 : part block8 3 = true := by decide +kernel
private theorem ok8_4 : part block8 4 = true := by decide +kernel
theorem block8_valid : block8.valid = true :=
  joinParts block8 ok8_0 ok8_1 ok8_2 ok8_3 ok8_4

def block11 : Block := ⟨83, 10, 72384, 7453, 7024, 0, 350020, 83110, 0, 58, 2168620, 21, 93, 64001368, 0, 4598888, 0⟩
private theorem ok11_0 : part block11 0 = true := by decide +kernel
private theorem ok11_1 : part block11 1 = true := by decide +kernel
private theorem ok11_2 : part block11 2 = true := by decide +kernel
private theorem ok11_3 : part block11 3 = true := by decide +kernel
private theorem ok11_4 : part block11 4 = true := by decide +kernel
theorem block11_valid : block11.valid = true :=
  joinParts block11 ok11_0 ok11_1 ok11_2 ok11_3 ok11_4

def block14 : Block := ⟨86, 4, 56367, 7985, 4182, 4276, 340097, 53469, 0, 72, 1973897, 20, 86, 63941546, 0, 4410974, 0⟩
private theorem ok14_0 : part block14 0 = true := by decide +kernel
private theorem ok14_1 : part block14 1 = true := by decide +kernel
private theorem ok14_2 : part block14 2 = true := by decide +kernel
private theorem ok14_3 : part block14 3 = true := by decide +kernel
private theorem ok14_4 : part block14 4 = true := by decide +kernel
theorem block14_valid : block14.valid = true :=
  joinParts block14 ok14_0 ok14_1 ok14_2 ok14_3 ok14_4

def block17 : Block := ⟨92, 15, 31021, 2857, 5488, 260, 257559, 0, 13580, 40, 2705767, 12, 15, 81691146, 0, 4622138, 0⟩
private theorem ok17_0 : part block17 0 = true := by decide +kernel
private theorem ok17_1 : part block17 1 = true := by decide +kernel
private theorem ok17_2 : part block17 2 = true := by decide +kernel
private theorem ok17_3 : part block17 3 = true := by decide +kernel
private theorem ok17_4 : part block17 4 = true := by decide +kernel
theorem block17_valid : block17.valid = true :=
  joinParts block17 ok17_0 ok17_1 ok17_2 ok17_3 ok17_4

def block20 : Block := ⟨90, 4, 153230, 19036, 13924, 0, 542762, 446557, 0, 98, 1619534, 0, 22, 62544617, 0, 4022346, 0⟩
private theorem ok20_0 : part block20 0 = true := by decide +kernel
private theorem ok20_1 : part block20 1 = true := by decide +kernel
private theorem ok20_2 : part block20 2 = true := by decide +kernel
private theorem ok20_3 : part block20 3 = true := by decide +kernel
private theorem ok20_4 : part block20 4 = true := by decide +kernel
theorem block20_valid : block20.valid = true :=
  joinParts block20 ok20_0 ok20_1 ok20_2 ok20_3 ok20_4

end Erdos151.Cap18.Q19
