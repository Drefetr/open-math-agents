import Order67ResidualTwelveExactAtlasTwentySevenIsoTargetData
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch09

/-! Lightweight closed certificate facts for the graph lift. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS76N1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS76N1.outside KernelS76N1.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS76N1.outside KernelS76N1.options = true := by decide +kernel

theorem masks : KernelS76N1.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS76N1

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS76N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[26, 36, 73, 64], 110, #[1, 2, 0, 9, 3, 11, 8, 10, 6, 5, 4, 7]⟩,
 ⟨[26, 38, 65, 64], 47, #[5, 1, 8, 2, 3, 7, 11, 9, 6, 0, 4, 10]⟩,
 ⟨[41, 6, 81, 4], 150, #[5, 1, 4, 9, 3, 11, 8, 10, 2, 7, 0, 6]⟩,
 ⟨[41, 6, 88, 4], 18, #[3, 6, 2, 10, 0, 8, 9, 11, 7, 4, 1, 5]⟩,
 ⟨[41, 14, 80, 4], 2, #[4, 5, 8, 6, 0, 9, 7, 11, 10, 2, 1, 3]⟩,
 ⟨[56, 5, 98, 4], 27, #[4, 5, 1, 10, 0, 9, 7, 11, 2, 6, 8, 3]⟩,
 ⟨[56, 5, 98, 64], 116, #[0, 1, 2, 8, 4, 10, 11, 6, 5, 3, 9, 7]⟩,
 ⟨[56, 6, 81, 4], 12, #[5, 6, 2, 9, 0, 8, 7, 11, 1, 10, 3, 4]⟩,
 ⟨[56, 6, 81, 64], 115, #[0, 1, 2, 7, 5, 10, 9, 6, 3, 8, 4, 11]⟩,
 ⟨[56, 6, 97, 4], 28, #[4, 6, 1, 10, 0, 7, 9, 11, 2, 5, 8, 3]⟩,
 ⟨[56, 6, 97, 64], 118, #[0, 1, 2, 9, 4, 11, 6, 8, 5, 3, 10, 7]⟩,
 ⟨[56, 21, 66, 4], 27, #[5, 4, 8, 6, 2, 9, 7, 11, 0, 10, 1, 3]⟩,
 ⟨[56, 21, 66, 64], 117, #[0, 1, 8, 2, 4, 11, 10, 7, 5, 9, 3, 6]⟩,
 ⟨[56, 22, 65, 4], 28, #[6, 4, 8, 5, 2, 9, 7, 11, 0, 10, 1, 3]⟩,
 ⟨[56, 22, 65, 64], 119, #[0, 1, 9, 2, 4, 6, 11, 8, 5, 10, 3, 7]⟩,
 ⟨[56, 38, 65, 4], 3, #[5, 6, 9, 3, 0, 7, 8, 11, 1, 4, 10, 2]⟩,
 ⟨[56, 38, 65, 64], 115, #[1, 0, 8, 4, 3, 10, 9, 11, 5, 2, 7, 6]⟩,
 ⟨[104, 18, 69, 16], 105, #[1, 0, 3, 8, 2, 10, 9, 7, 5, 6, 4, 11]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS76N2.outside KernelS76N2.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS76N2.outside KernelS76N2.options = true := by decide +kernel

theorem masks : KernelS76N2.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS76N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS76N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[9, 9, 36, 112], 74, #[6, 2, 3, 5, 10, 11, 1, 8, 9, 4, 7, 0]⟩,
 ⟨[9, 24, 36, 112], 172, #[0, 2, 1, 3, 6, 7, 4, 10, 9, 8, 11, 5]⟩,
 ⟨[10, 10, 52, 80], 68, #[6, 2, 3, 10, 5, 0, 11, 7, 9, 8, 4, 1]⟩,
 ⟨[10, 40, 52, 80], 106, #[0, 4, 3, 8, 1, 5, 6, 11, 7, 10, 9, 2]⟩,
 ⟨[12, 72, 48, 49], 110, #[0, 3, 1, 4, 10, 8, 5, 7, 9, 6, 11, 2]⟩,
 ⟨[12, 72, 48, 50], 109, #[0, 3, 1, 4, 7, 5, 8, 9, 11, 10, 6, 2]⟩,
 ⟨[12, 72, 48, 52], 27, #[6, 2, 5, 3, 7, 1, 0, 11, 8, 10, 9, 4]⟩,
 ⟨[12, 72, 48, 56], 47, #[6, 0, 1, 4, 9, 2, 3, 10, 11, 8, 7, 5]⟩,
 ⟨[12, 72, 48, 112], 166, #[0, 2, 1, 3, 8, 4, 5, 7, 11, 9, 10, 6]⟩,
 ⟨[12, 73, 48, 48], 171, #[0, 3, 7, 1, 2, 10, 5, 8, 11, 6, 9, 4]⟩,
 ⟨[12, 74, 48, 48], 173, #[0, 3, 6, 1, 2, 4, 10, 9, 11, 7, 8, 5]⟩,
 ⟨[12, 88, 33, 48], 165, #[0, 3, 7, 1, 2, 8, 4, 10, 11, 6, 9, 5]⟩,
 ⟨[12, 88, 48, 48], 8, #[6, 5, 8, 1, 2, 4, 0, 10, 7, 11, 9, 3]⟩,
 ⟨[12, 104, 48, 48], 50, #[6, 5, 9, 0, 1, 2, 4, 8, 7, 10, 11, 3]⟩,
 ⟨[13, 24, 36, 96], 3, #[3, 7, 2, 0, 5, 10, 1, 11, 8, 4, 9, 6]⟩,
 ⟨[13, 24, 96, 96], 22, #[0, 8, 2, 3, 4, 11, 5, 10, 7, 1, 9, 6]⟩,
 ⟨[13, 72, 48, 48], 21, #[0, 8, 2, 3, 4, 7, 5, 10, 11, 6, 9, 1]⟩,
 ⟨[14, 72, 48, 48], 20, #[0, 9, 2, 3, 4, 5, 8, 10, 11, 7, 6, 1]⟩,
 ⟨[26, 48, 72, 72], 53, #[6, 8, 5, 0, 1, 4, 9, 2, 11, 7, 3, 10]⟩,
 ⟨[48, 48, 72, 73], 168, #[0, 1, 2, 3, 8, 11, 5, 4, 10, 7, 6, 9]⟩,
 ⟨[48, 48, 72, 74], 169, #[0, 1, 2, 3, 7, 5, 10, 4, 9, 11, 6, 8]⟩,
 ⟨[48, 48, 72, 76], 167, #[0, 1, 2, 3, 9, 4, 5, 10, 11, 6, 7, 8]⟩,
 ⟨[48, 48, 72, 88], 51, #[6, 0, 1, 5, 9, 4, 2, 3, 7, 11, 10, 8]⟩,
 ⟨[48, 48, 72, 104], 9, #[6, 1, 2, 5, 8, 0, 4, 3, 7, 9, 11, 10]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS76N3.outside KernelS76N3.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS76N3.outside KernelS76N3.options = true := by decide +kernel

theorem masks : KernelS76N3.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS76N3
