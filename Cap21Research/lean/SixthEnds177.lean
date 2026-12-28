import SixthGrid177
import SixthInterval
import ZPrices
import SixthBlock01_177
import SixthBlock02_177
import SixthBlock03_177
import SixthBlock04_177
import SixthBlock05_177
import SixthBlock06_177
import SixthBlock07_177
import SixthBlock08_177
import SixthBlock09_177
import SixthBlock10_177
import SixthBlock11_177
import SixthBlock12_177
import SixthBlock13_177
import SixthBlock14_177
import SixthBlock15_177
import SixthBlock16_177
import SixthBlock17_177
import SixthBlock18_177
import SixthBlock19_177
import SixthBlock20_177
import SixthBlock21_177
import SixthBlock22_177
import SixthBlock23_177
import SixthBlock24_177
import SixthBlock25_177
import SixthBlock26_177
import SixthBlock27_177
import SixthBlock28_177
import SixthBlock29_177
import SixthBlock30_177
import SixthBlock31_177
import SixthBlock32_177
import SixthBlock33_177
import SixthBlock34_177
import SixthBlock35_177
import SixthBlock36_177
import SixthBlock37_177
import SixthBlock38_177
import SixthBlock39_177
import SixthBlock40_177
import SixthBlock41_177
import SixthBlock42_177
import SixthBlock43_177
import SixthBlock44_177
import SixthBlock45_177
import SixthBlock46_177
import SixthBlock47_177
import SixthBlock48_177
import SixthBlock49_177
import SixthBlock50_177
import SixthBlock51_177
import SixthBlock52_177
import SixthBlock53_177
import SixthBlock54_177

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.StepSix
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def sixEnds (p : Point) :=
  ∃ h a z v w t r y, Fixed p.pair p.flags h a 0 (ZCount.least p.flags) z v w t r y ∧
    Fixed p.pair p.flags h a p.bound (ZCount.least p.flags) z v w t r y

theorem sixthEnds177 : ∀ p ∈ sixthEnds, sixEnds p := by
  simp only [sixthEnds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  unfold sixEnds
  exact ⟨⟨_,_,_,_,_,_,_,_,sixthZero1,sixthTop1⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero2,sixthTop2⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero3,sixthTop3⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero4,sixthTop4⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero5,sixthTop5⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero6,sixthTop6⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero7,sixthTop7⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero8,sixthTop8⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero9,sixthTop9⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero11,sixthTop11⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero12,sixthTop12⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero13,sixthTop13⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero14,sixthTop14⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero15,sixthTop15⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero16,sixthTop16⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero17,sixthTop17⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero18,sixthTop18⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero19,sixthTop19⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero21,sixthTop21⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero22,sixthTop22⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero23,sixthTop23⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero24,sixthTop24⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero25,sixthTop25⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero26,sixthTop26⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero27,sixthTop27⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero29,sixthTop29⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero30,sixthTop30⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero31,sixthTop31⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero32,sixthTop32⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero33,sixthTop33⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero34,sixthTop34⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero35,sixthTop35⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero37,sixthTop37⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero38,sixthTop38⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero39,sixthTop39⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero40,sixthTop40⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero41,sixthTop41⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero42,sixthTop42⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero43,sixthTop43⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero44,sixthTop44⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero45,sixthTop45⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero46,sixthTop46⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero47,sixthTop47⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero48,sixthTop48⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero49,sixthTop49⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero51,sixthTop51⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero52,sixthTop52⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero53,sixthTop53⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero54,sixthTop54⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero55,sixthTop55⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero57,sixthTop57⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero58,sixthTop58⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero59,sixthTop59⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero60,sixthTop60⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero62,sixthTop62⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero63,sixthTop63⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero64,sixthTop64⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero66,sixthTop66⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero67,sixthTop67⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero69,sixthTop69⟩,
    ⟨_,_,_,_,_,_,_,_,sixthTop70,sixthTop70⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero72,sixthTop72⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero73,sixthTop73⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero74,sixthTop74⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero75,sixthTop75⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero76,sixthTop76⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero77,sixthTop77⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero78,sixthTop78⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero79,sixthTop79⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero81,sixthTop81⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero82,sixthTop82⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero83,sixthTop83⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero84,sixthTop84⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero85,sixthTop85⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero86,sixthTop86⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero87,sixthTop87⟩,
    ⟨_,_,_,_,_,_,_,_,sixthTop88,sixthTop88⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero89,sixthTop89⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero90,sixthTop90⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero91,sixthTop91⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero92,sixthTop92⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero93,sixthTop93⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero94,sixthTop94⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero95,sixthTop95⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero96,sixthTop96⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero97,sixthTop97⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero98,sixthTop98⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero99,sixthTop99⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero100,sixthTop100⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero101,sixthTop101⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero102,sixthTop102⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero103,sixthTop103⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero104,sixthTop104⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero105,sixthTop105⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero106,sixthTop106⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero108,sixthTop108⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero109,sixthTop109⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero110,sixthTop110⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero111,sixthTop111⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero113,sixthTop113⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero114,sixthTop114⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero115,sixthTop115⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero117,sixthTop117⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero118,sixthTop118⟩,
    ⟨_,_,_,_,_,_,_,_,sixthTop119,sixthTop119⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero120,sixthTop120⟩,
    ⟨_,_,_,_,_,_,_,_,sixthZero121,sixthTop121⟩,
    by simp⟩

#print axioms sixthEnds177
end Erdos151.Cap21.Paired
