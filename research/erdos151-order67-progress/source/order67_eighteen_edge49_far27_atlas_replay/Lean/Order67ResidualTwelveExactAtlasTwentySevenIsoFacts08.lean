import Order67ResidualTwelveExactAtlasTwentySevenIsoTargetData
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch08

/-! Lightweight closed certificate facts for the graph lift. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS57N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS57N2.outside KernelS57N2.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS57N2.outside KernelS57N2.options = true := by decide +kernel

theorem masks : KernelS57N2.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS57N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS57N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[9, 17, 96, 96], 41, #[6, 0, 1, 2, 3, 11, 5, 4, 10, 9, 7, 8]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS57N3.outside KernelS57N3.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS57N3.outside KernelS57N3.options = true := by decide +kernel

theorem masks : KernelS57N3.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS57N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS57N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS57N6.outside KernelS57N6.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS57N6.outside KernelS57N6.options = true := by decide +kernel

theorem masks : KernelS57N6.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS57N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS63N1.outside KernelS63N1.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS63N1.outside KernelS63N1.options = true := by decide +kernel

theorem masks : KernelS63N1.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N1

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[25, 6, 104, 4], 17, #[3, 6, 2, 10, 0, 8, 9, 11, 7, 1, 4, 5]⟩,
 ⟨[25, 7, 96, 4], 104, #[5, 1, 8, 2, 4, 10, 9, 11, 3, 0, 6, 7]⟩,
 ⟨[42, 20, 73, 64], 109, #[1, 2, 0, 11, 3, 6, 8, 7, 10, 4, 5, 9]⟩,
 ⟨[42, 52, 65, 64], 108, #[0, 1, 6, 3, 4, 8, 7, 10, 2, 5, 11, 9]⟩,
 ⟨[104, 6, 25, 2], 7, #[5, 6, 3, 10, 0, 9, 11, 7, 8, 4, 1, 2]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS63N2.outside KernelS63N2.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS63N2.outside KernelS63N2.options = true := by decide +kernel

theorem masks : KernelS63N2.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[9, 9, 20, 112], 73, #[6, 2, 3, 5, 10, 11, 4, 8, 9, 7, 0, 1]⟩,
 ⟨[9, 10, 20, 112], 152, #[0, 1, 2, 5, 6, 8, 7, 11, 9, 10, 3, 4]⟩,
 ⟨[10, 25, 20, 96], 176, #[1, 5, 7, 2, 0, 8, 6, 10, 9, 11, 3, 4]⟩,
 ⟨[13, 33, 80, 80], 26, #[6, 9, 1, 3, 4, 11, 5, 8, 2, 7, 0, 10]⟩,
 ⟨[33, 40, 66, 81], 28, #[5, 2, 6, 3, 9, 11, 10, 0, 4, 1, 8, 7]⟩,
 ⟨[33, 42, 80, 80], 170, #[0, 3, 7, 1, 2, 8, 10, 4, 5, 6, 11, 9]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS63N3.outside KernelS63N3.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS63N3.outside KernelS63N3.options = true := by decide +kernel

theorem masks : KernelS63N3.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[5, 112, 1, 24], 8, #[4, 3, 9, 0, 10, 11, 6, 8, 5, 7, 1, 2]⟩,
 ⟨[9, 112, 1, 20], 53, #[4, 3, 10, 2, 9, 11, 6, 8, 5, 7, 0, 1]⟩,
 ⟨[10, 20, 9, 96], 70, #[1, 5, 0, 10, 6, 8, 7, 11, 9, 4, 2, 3]⟩,
 ⟨[10, 22, 8, 96], 51, #[3, 2, 7, 4, 10, 6, 11, 9, 8, 5, 0, 1]⟩,
 ⟨[10, 96, 3, 20], 68, #[5, 1, 6, 8, 10, 9, 11, 7, 0, 4, 2, 3]⟩,
 ⟨[10, 96, 17, 20], 22, #[2, 1, 0, 7, 8, 9, 6, 11, 5, 10, 3, 4]⟩,
 ⟨[10, 104, 2, 20], 9, #[4, 3, 9, 0, 10, 6, 11, 8, 7, 5, 1, 2]⟩,
 ⟨[10, 112, 1, 20], 152, #[2, 0, 7, 1, 9, 8, 6, 10, 5, 11, 3, 4]⟩,
 ⟨[12, 49, 64, 18], 110, #[3, 0, 7, 1, 9, 8, 6, 10, 4, 11, 5, 2]⟩,
 ⟨[13, 48, 65, 16], 47, #[2, 7, 5, 10, 3, 11, 6, 9, 4, 8, 1, 0]⟩,
 ⟨[13, 49, 64, 16], 47, #[3, 8, 10, 5, 2, 11, 6, 9, 4, 7, 0, 1]⟩,
 ⟨[13, 112, 1, 16], 51, #[4, 8, 10, 2, 3, 11, 6, 9, 5, 7, 0, 1]⟩,
 ⟨[25, 96, 3, 4], 37, #[4, 9, 6, 7, 5, 11, 10, 8, 3, 2, 0, 1]⟩,
 ⟨[25, 96, 10, 4], 175, #[4, 7, 0, 10, 3, 6, 9, 8, 11, 5, 1, 2]⟩,
 ⟨[25, 104, 2, 4], 124, #[2, 7, 6, 0, 1, 9, 8, 10, 11, 5, 3, 4]⟩,
 ⟨[25, 112, 1, 4], 50, #[4, 8, 10, 2, 3, 11, 6, 9, 5, 7, 0, 1]⟩,
 ⟨[33, 66, 40, 80], 132, #[3, 4, 5, 6, 7, 8, 9, 2, 1, 0, 10, 11]⟩,
 ⟨[33, 74, 32, 80], 65, #[3, 4, 9, 2, 7, 6, 8, 1, 0, 5, 10, 11]⟩,
 ⟨[40, 81, 32, 66], 119, #[2, 0, 6, 4, 7, 8, 10, 5, 1, 3, 9, 11]⟩,
 ⟨[42, 81, 32, 64], 148, #[0, 6, 7, 1, 2, 9, 8, 5, 3, 4, 10, 11]⟩,
 ⟨[42, 96, 17, 64], 142, #[2, 10, 0, 6, 1, 9, 8, 5, 3, 4, 11, 7]⟩,
 ⟨[42, 112, 1, 64], 88, #[2, 6, 8, 3, 5, 7, 9, 1, 0, 4, 11, 10]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS63N4.outside KernelS63N4.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS63N4.outside KernelS63N4.options = true := by decide +kernel

theorem masks : KernelS63N4.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N4

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[5, 26, 112, 0], 122, #[1, 0, 7, 6, 2, 8, 9, 10, 5, 11, 3, 4]⟩,
 ⟨[7, 25, 96, 0], 39, #[4, 8, 9, 6, 5, 11, 10, 7, 3, 2, 0, 1]⟩,
 ⟨[12, 49, 82, 0], 167, #[1, 0, 7, 6, 2, 10, 8, 9, 3, 11, 4, 5]⟩,
 ⟨[24, 37, 70, 0], 41, #[2, 6, 7, 8, 3, 9, 10, 11, 0, 1, 4, 5]⟩,
 ⟨[33, 70, 88, 0], 171, #[1, 0, 9, 6, 2, 7, 8, 10, 5, 4, 3, 11]⟩,
 ⟨[33, 74, 84, 0], 173, #[1, 0, 8, 7, 2, 6, 9, 10, 4, 5, 3, 11]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS63N6.outside KernelS63N6.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS63N6.outside KernelS63N6.options = true := by decide +kernel

theorem masks : KernelS63N6.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS63N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS70N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS70N2.outside KernelS70N2.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS70N2.outside KernelS70N2.options = true := by decide +kernel

theorem masks : KernelS70N2.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS70N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS70N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[
 ⟨[10, 34, 80, 80], 25, #[6, 0, 1, 3, 4, 7, 11, 2, 10, 8, 5, 9]⟩,
 ⟨[10, 36, 80, 80], 176, #[0, 2, 1, 3, 4, 9, 10, 7, 11, 8, 5, 6]⟩,
 ⟨[33, 48, 66, 68], 2, #[6, 0, 4, 3, 2, 11, 9, 10, 1, 5, 8, 7]⟩,
 ⟨[33, 48, 68, 68], 104, #[2, 4, 5, 6, 7, 11, 3, 10, 0, 1, 8, 9]⟩,
 ⟨[34, 34, 80, 80], 39, #[6, 0, 1, 4, 5, 7, 11, 3, 2, 9, 10, 8]⟩,
 ⟨[34, 36, 80, 80], 175, #[0, 3, 4, 1, 2, 11, 8, 7, 5, 6, 10, 9]⟩
]

theorem checked :
    rows.all (isoCheck 7 4 KernelS70N3.outside KernelS70N3.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS70N3.outside KernelS70N3.options = true := by decide +kernel

theorem masks : KernelS70N3.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS70N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.IsoS70N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows : Array IsoWitness := #[

]

theorem checked :
    rows.all (isoCheck 7 4 KernelS70N6.outside KernelS70N6.near IsoTargets.rows) = true := by
  decide +kernel

theorem widths : widthOptionsCheck 7 KernelS70N6.outside KernelS70N6.options = true := by decide +kernel

theorem masks : KernelS70N6.witnessMasks = rows.map (·.masks) := by decide +kernel

end Erdos151.Order67.ResidualTwelveTwentySeven.IsoS70N6
