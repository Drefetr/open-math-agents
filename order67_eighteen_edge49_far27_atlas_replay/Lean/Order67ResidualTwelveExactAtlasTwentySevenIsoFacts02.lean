import Order67ResidualTwelveExactAtlasTwentySevenIsoTargetData
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch02

/-! Lightweight closed certificate facts for the graph lift. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS46N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS46N6.outside KernelS46N6.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS46N6.outside KernelS46N6.options = true := by decide +kernel

theorem masks : KernelS46N6.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS46N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS55N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS55N6.outside KernelS55N6.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS55N6.outside KernelS55N6.options = true := by decide +kernel

theorem masks : KernelS55N6.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS55N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS56N1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[13, 51, 80, 80], 149, #[5, 1, 8, 3, 4, 11, 7, 2, 0, 10, 6, 9]⟩,
 ⟨[13, 54, 80, 80], 24, #[6, 5, 9, 0, 1, 7, 4, 8, 2, 11, 3, 10]⟩,
 ⟨[13, 116, 18, 18], 23, #[6, 5, 9, 0, 1, 8, 10, 7, 2, 11, 3, 4]⟩,
 ⟨[14, 51, 80, 80], 7, #[6, 5, 8, 1, 2, 7, 10, 0, 3, 11, 4, 9]⟩,
 ⟨[14, 51, 80, 96], 105, #[0, 1, 11, 5, 4, 9, 8, 2, 3, 6, 10, 7]⟩,
 ⟨[15, 100, 18, 18], 48, #[5, 7, 6, 0, 1, 10, 11, 8, 4, 9, 2, 3]⟩,
 ⟨[41, 54, 66, 80], 107, #[0, 1, 10, 4, 3, 7, 9, 5, 2, 6, 11, 8]⟩,
 ⟨[41, 54, 80, 80], 49, #[6, 5, 8, 0, 1, 7, 4, 3, 2, 11, 10, 9]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS56N1.outside KernelS56N1.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS56N1.outside KernelS56N1.options = true := by decide +kernel

theorem masks : KernelS56N1.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS56N1
