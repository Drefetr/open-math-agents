import order67_lean.prices34.Full

namespace Erdos151.Order67.Prices34.Tests
open Certificates Sparse

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

-- Drop the first cell. Also exercise a mask with an interior hole.
example : masks.flatMap Mask.expand ≠ points.drop 1 := by decide +kernel
example : (Mask.mk 18 0 18 (2^83+2^85)).expand =
    [⟨18,0,18,83⟩, ⟨18,0,18,85⟩] := by decide +kernel
example : (⟨18, 0, 18, 100⟩ : Point) ∉ points := by decide +kernel

-- The unrounded 1368 is still in the pilot. The next X leaves it.
def border : Point := ⟨18, 0, 18, 90⟩
def above : Point := ⟨18, 0, 18, 91⟩
example : border ∈ pilot ∧ border.unrounded = 1368 ∧ border.width = 1366 ∧
    above ∈ points ∧ above.key = (18,0,1370) ∧ above ∉ pilot := by decide +kernel
example : ({price01 with wCap := 1365} : Card).atPoint border = false := by decide +kernel
example : price01.atPoint above = false := by decide +kernel
example : ({price01 with rawMax := 1287515835892} : Card).atPoint border = false := by
  decide +kernel

-- Increase the first coefficient of the attaining Y(12,3) column from 1 to 2.
example : entry (slices price01.witness) 3 = 1 ∧
    entry (slices (price01.witness+1024)) 3 = 2 ∧
    price01.good (price01.witness+1024) = false := by decide +kernel
example : ({price02 with low := -7036} : Card).good price02.witness = false := by decide +kernel

-- The bound row B has a nonzero ordinary price on the second 1378 step.
example : price06.w (price06.eqs+1) = -142935360116159 ∧
    price06.fixed (price06.eqs+1) = -16 ∧
    priced price06.n price06.w scale price06.n = 100000000000 := by decide +kernel

-- A repeated index straddles the two slices. Excess words cannot be ignored.
example : (slices price11.witness).length = 2 ∧
    entry (slices price11.witness) 228 = -2971470 := by decide +kernel
example : price11.good (price11.witness + 2^832) = false := by decide +kernel

-- Premature termination, incorrect chaining, and the wrong mixed starting cap.
example : chain 27 [.p01] = false := by decide +kernel
example : chain 27 [.p01, .p06] = false := by decide +kernel
example : chain 27 [.p09] = false ∧ chain 25 [.p09] = true := by decide +kernel
example : chain 27 [.p05, .p06] = true ∧ price05.nextCap = 8 := by decide +kernel
example : ({price01 with nextCap := 5} : Card).test = false := by decide +kernel
example : check (rows 13001 price01.rawMax price01.low) [1,1,-price01.low]
    (target price01.num) = false := by decide +kernel

end Erdos151.Order67.Prices34.Tests
