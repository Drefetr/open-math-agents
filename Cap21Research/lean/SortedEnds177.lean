import SortedGrid177
import SortedInterval
import ZPrices
import SortedBlock01_177
import SortedBlock02_177
import SortedBlock03_177
import SortedBlock04_177
import SortedBlock05_177
import SortedBlock06_177
import SortedBlock07_177
import SortedBlock08_177
import SortedBlock09_177
import SortedBlock10_177
import SortedBlock11_177
import SortedBlock12_177
import SortedBlock13_177
import SortedBlock14_177
import SortedBlock15_177
import SortedBlock16_177
import SortedBlock17_177
import SortedBlock18_177
import SortedBlock19_177
import SortedBlock20_177
import SortedBlock21_177
import SortedBlock22_177
import SortedBlock23_177
import SortedBlock24_177

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def feeEnds (p : Point) :=
  ∃ h a z v w t r y g, Fixed p.pair p.flags h a 0 (ZCount.least p.flags) z v w t r y g ∧
    Fixed p.pair p.flags h a p.bound (ZCount.least p.flags) z v w t r y g

theorem sortedEnds177 : ∀ p ∈ sortedEnds, feeEnds p := by
  simp only [sortedEnds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  unfold feeEnds
  exact ⟨⟨_,_,_,_,_,_,_,_,_,sortedZero1,sortedTop1⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero2,sortedTop2⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero3,sortedTop3⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero4,sortedTop4⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero5,sortedTop5⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero6,sortedTop6⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero7,sortedTop7⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero11,sortedTop11⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero12,sortedTop12⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero13,sortedTop13⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero14,sortedTop14⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero15,sortedTop15⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedTop16,sortedTop16⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero21,sortedTop21⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero22,sortedTop22⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero23,sortedTop23⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedTop24,sortedTop24⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero29,sortedTop29⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero30,sortedTop30⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero31,sortedTop31⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero32,sortedTop32⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero33,sortedTop33⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero37,sortedTop37⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero38,sortedTop38⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero39,sortedTop39⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero40,sortedTop40⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedTop41,sortedTop41⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero44,sortedTop44⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero45,sortedTop45⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero46,sortedTop46⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero47,sortedTop47⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero51,sortedTop51⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero52,sortedTop52⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero53,sortedTop53⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero57,sortedTop57⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero58,sortedTop58⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero62,sortedTop62⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero72,sortedTop72⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedTop73,sortedTop73⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero81,sortedTop81⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero82,sortedTop82⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero83,sortedTop83⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero89,sortedTop89⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero90,sortedTop90⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedTop91,sortedTop91⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero96,sortedTop96⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero97,sortedTop97⟩,
    ⟨_,_,_,_,_,_,_,_,_,sortedZero102,sortedTop102⟩,
    by simp⟩

#print axioms sortedEnds177
end Erdos151.Cap21.Paired
