import Order67ResidualTwelveExactAtlasTwentySevenIsoTargetData
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch11

/-! Lightweight closed certificate facts for the graph lift. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS88N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[33, 33, 68, 72], 37, #[6, 0, 1, 4, 5, 11, 3, 9, 8, 2, 10, 7]⟩,
 ⟨[33, 33, 72, 72], 6, #[0, 6, 7, 4, 5, 10, 3, 2, 11, 1, 9, 8]⟩,
 ⟨[33, 34, 68, 72], 174, #[0, 1, 2, 3, 4, 6, 8, 7, 9, 5, 10, 11]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS88N3.outside KernelS88N3.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS88N3.outside KernelS88N3.options = true := by decide +kernel

theorem masks : KernelS88N3.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS88N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS88N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS88N6.outside KernelS88N6.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS88N6.outside KernelS88N6.options = true := by decide +kernel

theorem masks : KernelS88N6.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS88N6
