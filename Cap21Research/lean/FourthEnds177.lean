import FourthGrid177
import FourthInterval
import ZPrices
import FourthBlock01_177
import FourthBlock02_177
import FourthBlock03_177
import FourthBlock04_177
import FourthBlock05_177
import FourthBlock06_177
import FourthBlock07_177
import FourthBlock08_177
import FourthBlock09_177
import FourthBlock10_177
import FourthBlock11_177
import FourthBlock12_177
import FourthBlock13_177
import FourthBlock14_177
import FourthBlock15_177
import FourthBlock16_177
import FourthBlock17_177
import FourthBlock18_177
import FourthBlock19_177
import FourthBlock20_177
import FourthBlock21_177
import FourthBlock22_177
import FourthBlock23_177
import FourthBlock24_177
import FourthBlock25_177
import FourthBlock26_177
import FourthBlock27_177
import FourthBlock28_177
import FourthBlock29_177
import FourthBlock30_177
import FourthBlock31_177
import FourthBlock32_177
import FourthBlock33_177
import FourthBlock34_177
import FourthBlock35_177
import FourthBlock36_177
import FourthBlock37_177
import FourthBlock38_177
import FourthBlock39_177
import FourthBlock40_177
import FourthBlock41_177
import FourthBlock42_177
import FourthBlock43_177
import FourthBlock44_177
import FourthBlock45_177
import FourthBlock46_177
import FourthBlock47_177
import FourthBlock48_177
import FourthBlock49_177
import FourthBlock50_177
import FourthBlock51_177
import FourthBlock52_177
import FourthBlock53_177
import FourthBlock54_177
import FourthBlock55_177

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.StepFour
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def fourEnds (p : Point) :=
  ∃ h a z v w t, Fixed p.pair p.flags h a 0 (ZCount.least p.flags) z v w t ∧
    Fixed p.pair p.flags h a p.bound (ZCount.least p.flags) z v w t

theorem fourthEnds177 : ∀ p ∈ fourthEnds, fourEnds p := by
  simp only [fourthEnds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  unfold fourEnds
  exact ⟨⟨_,_,_,_,_,_,fourthZero1,fourthTop1⟩,
    ⟨_,_,_,_,_,_,fourthZero2,fourthTop2⟩,
    ⟨_,_,_,_,_,_,fourthZero3,fourthTop3⟩,
    ⟨_,_,_,_,_,_,fourthZero4,fourthTop4⟩,
    ⟨_,_,_,_,_,_,fourthZero5,fourthTop5⟩,
    ⟨_,_,_,_,_,_,fourthZero6,fourthTop6⟩,
    ⟨_,_,_,_,_,_,fourthZero7,fourthTop7⟩,
    ⟨_,_,_,_,_,_,fourthZero8,fourthTop8⟩,
    ⟨_,_,_,_,_,_,fourthZero9,fourthTop9⟩,
    ⟨_,_,_,_,_,_,fourthZero11,fourthTop11⟩,
    ⟨_,_,_,_,_,_,fourthZero12,fourthTop12⟩,
    ⟨_,_,_,_,_,_,fourthZero13,fourthTop13⟩,
    ⟨_,_,_,_,_,_,fourthZero14,fourthTop14⟩,
    ⟨_,_,_,_,_,_,fourthZero15,fourthTop15⟩,
    ⟨_,_,_,_,_,_,fourthZero16,fourthTop16⟩,
    ⟨_,_,_,_,_,_,fourthZero17,fourthTop17⟩,
    ⟨_,_,_,_,_,_,fourthZero18,fourthTop18⟩,
    ⟨_,_,_,_,_,_,fourthZero19,fourthTop19⟩,
    ⟨_,_,_,_,_,_,fourthTop20,fourthTop20⟩,
    ⟨_,_,_,_,_,_,fourthZero21,fourthTop21⟩,
    ⟨_,_,_,_,_,_,fourthZero22,fourthTop22⟩,
    ⟨_,_,_,_,_,_,fourthZero23,fourthTop23⟩,
    ⟨_,_,_,_,_,_,fourthZero24,fourthTop24⟩,
    ⟨_,_,_,_,_,_,fourthZero25,fourthTop25⟩,
    ⟨_,_,_,_,_,_,fourthZero26,fourthTop26⟩,
    ⟨_,_,_,_,_,_,fourthZero27,fourthTop27⟩,
    ⟨_,_,_,_,_,_,fourthZero29,fourthTop29⟩,
    ⟨_,_,_,_,_,_,fourthZero30,fourthTop30⟩,
    ⟨_,_,_,_,_,_,fourthZero31,fourthTop31⟩,
    ⟨_,_,_,_,_,_,fourthZero32,fourthTop32⟩,
    ⟨_,_,_,_,_,_,fourthZero33,fourthTop33⟩,
    ⟨_,_,_,_,_,_,fourthZero34,fourthTop34⟩,
    ⟨_,_,_,_,_,_,fourthZero35,fourthTop35⟩,
    ⟨_,_,_,_,_,_,fourthZero37,fourthTop37⟩,
    ⟨_,_,_,_,_,_,fourthZero38,fourthTop38⟩,
    ⟨_,_,_,_,_,_,fourthZero39,fourthTop39⟩,
    ⟨_,_,_,_,_,_,fourthZero40,fourthTop40⟩,
    ⟨_,_,_,_,_,_,fourthZero41,fourthTop41⟩,
    ⟨_,_,_,_,_,_,fourthZero42,fourthTop42⟩,
    ⟨_,_,_,_,_,_,fourthZero43,fourthTop43⟩,
    ⟨_,_,_,_,_,_,fourthZero44,fourthTop44⟩,
    ⟨_,_,_,_,_,_,fourthZero45,fourthTop45⟩,
    ⟨_,_,_,_,_,_,fourthZero46,fourthTop46⟩,
    ⟨_,_,_,_,_,_,fourthZero47,fourthTop47⟩,
    ⟨_,_,_,_,_,_,fourthZero48,fourthTop48⟩,
    ⟨_,_,_,_,_,_,fourthZero49,fourthTop49⟩,
    ⟨_,_,_,_,_,_,fourthZero51,fourthTop51⟩,
    ⟨_,_,_,_,_,_,fourthZero52,fourthTop52⟩,
    ⟨_,_,_,_,_,_,fourthZero53,fourthTop53⟩,
    ⟨_,_,_,_,_,_,fourthZero54,fourthTop54⟩,
    ⟨_,_,_,_,_,_,fourthZero55,fourthTop55⟩,
    ⟨_,_,_,_,_,_,fourthZero57,fourthTop57⟩,
    ⟨_,_,_,_,_,_,fourthZero58,fourthTop58⟩,
    ⟨_,_,_,_,_,_,fourthZero59,fourthTop59⟩,
    ⟨_,_,_,_,_,_,fourthZero60,fourthTop60⟩,
    ⟨_,_,_,_,_,_,fourthZero62,fourthTop62⟩,
    ⟨_,_,_,_,_,_,fourthZero63,fourthTop63⟩,
    ⟨_,_,_,_,_,_,fourthZero64,fourthTop64⟩,
    ⟨_,_,_,_,_,_,fourthZero66,fourthTop66⟩,
    ⟨_,_,_,_,_,_,fourthZero67,fourthTop67⟩,
    ⟨_,_,_,_,_,_,fourthZero69,fourthTop69⟩,
    ⟨_,_,_,_,_,_,fourthTop70,fourthTop70⟩,
    ⟨_,_,_,_,_,_,fourthZero72,fourthTop72⟩,
    ⟨_,_,_,_,_,_,fourthZero73,fourthTop73⟩,
    ⟨_,_,_,_,_,_,fourthZero74,fourthTop74⟩,
    ⟨_,_,_,_,_,_,fourthZero75,fourthTop75⟩,
    ⟨_,_,_,_,_,_,fourthZero76,fourthTop76⟩,
    ⟨_,_,_,_,_,_,fourthZero77,fourthTop77⟩,
    ⟨_,_,_,_,_,_,fourthZero78,fourthTop78⟩,
    ⟨_,_,_,_,_,_,fourthZero79,fourthTop79⟩,
    ⟨_,_,_,_,_,_,fourthZero81,fourthTop81⟩,
    ⟨_,_,_,_,_,_,fourthZero82,fourthTop82⟩,
    ⟨_,_,_,_,_,_,fourthZero83,fourthTop83⟩,
    ⟨_,_,_,_,_,_,fourthZero84,fourthTop84⟩,
    ⟨_,_,_,_,_,_,fourthZero85,fourthTop85⟩,
    ⟨_,_,_,_,_,_,fourthZero86,fourthTop86⟩,
    ⟨_,_,_,_,_,_,fourthZero87,fourthTop87⟩,
    ⟨_,_,_,_,_,_,fourthTop88,fourthTop88⟩,
    ⟨_,_,_,_,_,_,fourthZero89,fourthTop89⟩,
    ⟨_,_,_,_,_,_,fourthZero90,fourthTop90⟩,
    ⟨_,_,_,_,_,_,fourthZero91,fourthTop91⟩,
    ⟨_,_,_,_,_,_,fourthZero92,fourthTop92⟩,
    ⟨_,_,_,_,_,_,fourthZero93,fourthTop93⟩,
    ⟨_,_,_,_,_,_,fourthZero94,fourthTop94⟩,
    ⟨_,_,_,_,_,_,fourthZero95,fourthTop95⟩,
    ⟨_,_,_,_,_,_,fourthZero96,fourthTop96⟩,
    ⟨_,_,_,_,_,_,fourthZero97,fourthTop97⟩,
    ⟨_,_,_,_,_,_,fourthZero98,fourthTop98⟩,
    ⟨_,_,_,_,_,_,fourthZero99,fourthTop99⟩,
    ⟨_,_,_,_,_,_,fourthZero100,fourthTop100⟩,
    ⟨_,_,_,_,_,_,fourthZero101,fourthTop101⟩,
    ⟨_,_,_,_,_,_,fourthZero102,fourthTop102⟩,
    ⟨_,_,_,_,_,_,fourthZero103,fourthTop103⟩,
    ⟨_,_,_,_,_,_,fourthZero104,fourthTop104⟩,
    ⟨_,_,_,_,_,_,fourthZero105,fourthTop105⟩,
    ⟨_,_,_,_,_,_,fourthZero106,fourthTop106⟩,
    ⟨_,_,_,_,_,_,fourthZero108,fourthTop108⟩,
    ⟨_,_,_,_,_,_,fourthZero109,fourthTop109⟩,
    ⟨_,_,_,_,_,_,fourthZero110,fourthTop110⟩,
    ⟨_,_,_,_,_,_,fourthZero111,fourthTop111⟩,
    ⟨_,_,_,_,_,_,fourthZero113,fourthTop113⟩,
    ⟨_,_,_,_,_,_,fourthZero114,fourthTop114⟩,
    ⟨_,_,_,_,_,_,fourthZero115,fourthTop115⟩,
    ⟨_,_,_,_,_,_,fourthZero117,fourthTop117⟩,
    ⟨_,_,_,_,_,_,fourthZero118,fourthTop118⟩,
    ⟨_,_,_,_,_,_,fourthZero119,fourthTop119⟩,
    ⟨_,_,_,_,_,_,fourthZero120,fourthTop120⟩,
    ⟨_,_,_,_,_,_,fourthZero121,fourthTop121⟩,
    ⟨_,_,_,_,_,_,fourthTop122,fourthTop122⟩,
    by simp⟩

#print axioms fourthEnds177
end Erdos151.Cap21.Paired
