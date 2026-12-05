import Order67ResidualTwelveExactAtlasTwentySevenIsoTargetData
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch04

/-! Lightweight closed certificate facts for the graph lift. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS56N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[6, 13, 24, 112], 22, #[1, 2, 7, 5, 6, 9, 0, 8, 10, 11, 3, 4]⟩,
 ⟨[9, 14, 20, 112], 133, #[3, 5, 7, 4, 6, 8, 0, 9, 11, 10, 1, 2]⟩,
 ⟨[10, 10, 20, 108], 16, #[0, 4, 5, 2, 10, 1, 8, 9, 11, 3, 6, 7]⟩,
 ⟨[10, 10, 21, 100], 122, #[0, 1, 2, 10, 8, 9, 6, 11, 7, 5, 3, 4]⟩,
 ⟨[10, 10, 22, 100], 73, #[4, 0, 1, 8, 9, 6, 11, 7, 10, 5, 2, 3]⟩,
 ⟨[10, 10, 52, 100], 5, #[1, 2, 3, 8, 9, 0, 7, 11, 6, 4, 10, 5]⟩,
 ⟨[10, 11, 20, 100], 70, #[0, 4, 11, 1, 6, 7, 8, 10, 9, 5, 2, 3]⟩,
 ⟨[10, 14, 20, 100], 26, #[5, 2, 8, 0, 10, 6, 7, 11, 9, 1, 3, 4]⟩,
 ⟨[10, 26, 20, 100], 5, #[0, 5, 10, 4, 6, 1, 7, 11, 9, 8, 2, 3]⟩,
 ⟨[10, 34, 84, 100], 116, #[2, 0, 4, 6, 10, 3, 8, 9, 1, 5, 7, 11]⟩,
 ⟨[10, 42, 20, 100], 114, #[2, 4, 9, 0, 6, 3, 11, 8, 7, 1, 10, 5]⟩,
 ⟨[11, 14, 20, 96], 176, #[2, 10, 11, 1, 0, 6, 8, 7, 9, 5, 3, 4]⟩,
 ⟨[12, 40, 22, 81], 118, #[2, 4, 0, 6, 8, 10, 3, 7, 9, 11, 1, 5]⟩,
 ⟨[13, 35, 80, 80], 1, #[4, 9, 10, 2, 3, 11, 6, 5, 0, 7, 1, 8]⟩,
 ⟨[13, 38, 24, 80], 115, #[2, 9, 6, 5, 0, 8, 4, 10, 11, 7, 3, 1]⟩,
 ⟨[13, 38, 80, 80], 123, #[0, 9, 8, 1, 2, 11, 4, 10, 5, 7, 3, 6]⟩,
 ⟨[14, 41, 80, 80], 133, #[0, 7, 9, 1, 2, 10, 3, 5, 11, 8, 4, 6]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS56N3.outside KernelS56N3.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS56N3.outside KernelS56N3.options = true := by decide +kernel

theorem masks : KernelS56N3.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS56N3
