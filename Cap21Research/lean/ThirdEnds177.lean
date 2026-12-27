import ThirdGrid177
import ThirdInterval
import ZPrices
import ThirdBlock01_177
import ThirdBlock02_177
import ThirdBlock03_177
import ThirdBlock04_177
import ThirdBlock05_177
import ThirdBlock06_177
import ThirdBlock07_177
import ThirdBlock08_177
import ThirdBlock09_177
import ThirdBlock10_177
import ThirdBlock11_177
import ThirdBlock12_177
import ThirdBlock13_177
import ThirdBlock14_177
import ThirdBlock15_177
import ThirdBlock16_177
import ThirdBlock17_177
import ThirdBlock18_177
import ThirdBlock19_177
import ThirdBlock20_177
import ThirdBlock21_177
import ThirdBlock22_177
import ThirdBlock23_177
import ThirdBlock24_177
import ThirdBlock25_177
import ThirdBlock26_177
import ThirdBlock27_177
import ThirdBlock28_177
import ThirdBlock29_177
import ThirdBlock30_177
import ThirdBlock31_177
import ThirdBlock32_177
import ThirdBlock33_177
import ThirdBlock34_177
import ThirdBlock35_177
import ThirdBlock36_177
import ThirdBlock37_177
import ThirdBlock38_177
import ThirdBlock39_177
import ThirdBlock40_177
import ThirdBlock41_177
import ThirdBlock42_177
import ThirdBlock43_177
import ThirdBlock44_177
import ThirdBlock45_177
import ThirdBlock46_177
import ThirdBlock47_177
import ThirdBlock48_177
import ThirdBlock49_177
import ThirdBlock50_177
import ThirdBlock51_177
import ThirdBlock52_177
import ThirdBlock53_177
import ThirdBlock54_177
import ThirdBlock55_177
import ThirdBlock56_177

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.StepThree
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def threeEnds (p : Point) :=
  ∃ h a z v w, Fixed p.pair p.flags h a 0 (ZCount.least p.flags) z v w ∧
    Fixed p.pair p.flags h a p.bound (ZCount.least p.flags) z v w

theorem thirdEnds177 : ∀ p ∈ thirdEnds, threeEnds p := by
  simp only [thirdEnds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  unfold threeEnds
  exact ⟨⟨_,_,_,_,_,thirdZero1,thirdTop1⟩,
    ⟨_,_,_,_,_,thirdZero2,thirdTop2⟩,
    ⟨_,_,_,_,_,thirdZero3,thirdTop3⟩,
    ⟨_,_,_,_,_,thirdZero4,thirdTop4⟩,
    ⟨_,_,_,_,_,thirdZero5,thirdTop5⟩,
    ⟨_,_,_,_,_,thirdZero6,thirdTop6⟩,
    ⟨_,_,_,_,_,thirdZero7,thirdTop7⟩,
    ⟨_,_,_,_,_,thirdZero8,thirdTop8⟩,
    ⟨_,_,_,_,_,thirdZero9,thirdTop9⟩,
    ⟨_,_,_,_,_,thirdZero11,thirdTop11⟩,
    ⟨_,_,_,_,_,thirdZero12,thirdTop12⟩,
    ⟨_,_,_,_,_,thirdZero13,thirdTop13⟩,
    ⟨_,_,_,_,_,thirdZero14,thirdTop14⟩,
    ⟨_,_,_,_,_,thirdZero15,thirdTop15⟩,
    ⟨_,_,_,_,_,thirdZero16,thirdTop16⟩,
    ⟨_,_,_,_,_,thirdZero17,thirdTop17⟩,
    ⟨_,_,_,_,_,thirdZero18,thirdTop18⟩,
    ⟨_,_,_,_,_,thirdZero19,thirdTop19⟩,
    ⟨_,_,_,_,_,thirdZero20,thirdTop20⟩,
    ⟨_,_,_,_,_,thirdZero21,thirdTop21⟩,
    ⟨_,_,_,_,_,thirdZero22,thirdTop22⟩,
    ⟨_,_,_,_,_,thirdZero23,thirdTop23⟩,
    ⟨_,_,_,_,_,thirdZero24,thirdTop24⟩,
    ⟨_,_,_,_,_,thirdZero25,thirdTop25⟩,
    ⟨_,_,_,_,_,thirdZero26,thirdTop26⟩,
    ⟨_,_,_,_,_,thirdZero27,thirdTop27⟩,
    ⟨_,_,_,_,_,thirdZero29,thirdTop29⟩,
    ⟨_,_,_,_,_,thirdZero30,thirdTop30⟩,
    ⟨_,_,_,_,_,thirdZero31,thirdTop31⟩,
    ⟨_,_,_,_,_,thirdZero32,thirdTop32⟩,
    ⟨_,_,_,_,_,thirdZero33,thirdTop33⟩,
    ⟨_,_,_,_,_,thirdZero34,thirdTop34⟩,
    ⟨_,_,_,_,_,thirdZero35,thirdTop35⟩,
    ⟨_,_,_,_,_,thirdZero37,thirdTop37⟩,
    ⟨_,_,_,_,_,thirdZero38,thirdTop38⟩,
    ⟨_,_,_,_,_,thirdZero39,thirdTop39⟩,
    ⟨_,_,_,_,_,thirdZero40,thirdTop40⟩,
    ⟨_,_,_,_,_,thirdZero41,thirdTop41⟩,
    ⟨_,_,_,_,_,thirdZero42,thirdTop42⟩,
    ⟨_,_,_,_,_,thirdZero43,thirdTop43⟩,
    ⟨_,_,_,_,_,thirdZero44,thirdTop44⟩,
    ⟨_,_,_,_,_,thirdZero45,thirdTop45⟩,
    ⟨_,_,_,_,_,thirdZero46,thirdTop46⟩,
    ⟨_,_,_,_,_,thirdZero47,thirdTop47⟩,
    ⟨_,_,_,_,_,thirdZero48,thirdTop48⟩,
    ⟨_,_,_,_,_,thirdZero49,thirdTop49⟩,
    ⟨_,_,_,_,_,thirdZero51,thirdTop51⟩,
    ⟨_,_,_,_,_,thirdZero52,thirdTop52⟩,
    ⟨_,_,_,_,_,thirdZero53,thirdTop53⟩,
    ⟨_,_,_,_,_,thirdZero54,thirdTop54⟩,
    ⟨_,_,_,_,_,thirdZero55,thirdTop55⟩,
    ⟨_,_,_,_,_,thirdZero57,thirdTop57⟩,
    ⟨_,_,_,_,_,thirdZero58,thirdTop58⟩,
    ⟨_,_,_,_,_,thirdZero59,thirdTop59⟩,
    ⟨_,_,_,_,_,thirdZero60,thirdTop60⟩,
    ⟨_,_,_,_,_,thirdZero62,thirdTop62⟩,
    ⟨_,_,_,_,_,thirdZero63,thirdTop63⟩,
    ⟨_,_,_,_,_,thirdZero64,thirdTop64⟩,
    ⟨_,_,_,_,_,thirdZero66,thirdTop66⟩,
    ⟨_,_,_,_,_,thirdZero67,thirdTop67⟩,
    ⟨_,_,_,_,_,thirdZero69,thirdTop69⟩,
    ⟨_,_,_,_,_,thirdTop70,thirdTop70⟩,
    ⟨_,_,_,_,_,thirdZero72,thirdTop72⟩,
    ⟨_,_,_,_,_,thirdZero73,thirdTop73⟩,
    ⟨_,_,_,_,_,thirdZero74,thirdTop74⟩,
    ⟨_,_,_,_,_,thirdZero75,thirdTop75⟩,
    ⟨_,_,_,_,_,thirdZero76,thirdTop76⟩,
    ⟨_,_,_,_,_,thirdZero77,thirdTop77⟩,
    ⟨_,_,_,_,_,thirdZero78,thirdTop78⟩,
    ⟨_,_,_,_,_,thirdZero79,thirdTop79⟩,
    ⟨_,_,_,_,_,thirdZero81,thirdTop81⟩,
    ⟨_,_,_,_,_,thirdZero82,thirdTop82⟩,
    ⟨_,_,_,_,_,thirdZero83,thirdTop83⟩,
    ⟨_,_,_,_,_,thirdZero84,thirdTop84⟩,
    ⟨_,_,_,_,_,thirdZero85,thirdTop85⟩,
    ⟨_,_,_,_,_,thirdZero86,thirdTop86⟩,
    ⟨_,_,_,_,_,thirdZero87,thirdTop87⟩,
    ⟨_,_,_,_,_,thirdZero88,thirdTop88⟩,
    ⟨_,_,_,_,_,thirdZero89,thirdTop89⟩,
    ⟨_,_,_,_,_,thirdZero90,thirdTop90⟩,
    ⟨_,_,_,_,_,thirdZero91,thirdTop91⟩,
    ⟨_,_,_,_,_,thirdZero92,thirdTop92⟩,
    ⟨_,_,_,_,_,thirdZero93,thirdTop93⟩,
    ⟨_,_,_,_,_,thirdZero94,thirdTop94⟩,
    ⟨_,_,_,_,_,thirdZero95,thirdTop95⟩,
    ⟨_,_,_,_,_,thirdZero96,thirdTop96⟩,
    ⟨_,_,_,_,_,thirdZero97,thirdTop97⟩,
    ⟨_,_,_,_,_,thirdZero98,thirdTop98⟩,
    ⟨_,_,_,_,_,thirdZero99,thirdTop99⟩,
    ⟨_,_,_,_,_,thirdZero100,thirdTop100⟩,
    ⟨_,_,_,_,_,thirdZero101,thirdTop101⟩,
    ⟨_,_,_,_,_,thirdZero102,thirdTop102⟩,
    ⟨_,_,_,_,_,thirdZero103,thirdTop103⟩,
    ⟨_,_,_,_,_,thirdZero104,thirdTop104⟩,
    ⟨_,_,_,_,_,thirdZero105,thirdTop105⟩,
    ⟨_,_,_,_,_,thirdZero106,thirdTop106⟩,
    ⟨_,_,_,_,_,thirdZero108,thirdTop108⟩,
    ⟨_,_,_,_,_,thirdZero109,thirdTop109⟩,
    ⟨_,_,_,_,_,thirdZero110,thirdTop110⟩,
    ⟨_,_,_,_,_,thirdZero111,thirdTop111⟩,
    ⟨_,_,_,_,_,thirdZero113,thirdTop113⟩,
    ⟨_,_,_,_,_,thirdZero114,thirdTop114⟩,
    ⟨_,_,_,_,_,thirdZero115,thirdTop115⟩,
    ⟨_,_,_,_,_,thirdTop116,thirdTop116⟩,
    ⟨_,_,_,_,_,thirdZero117,thirdTop117⟩,
    ⟨_,_,_,_,_,thirdZero118,thirdTop118⟩,
    ⟨_,_,_,_,_,thirdZero119,thirdTop119⟩,
    ⟨_,_,_,_,_,thirdZero120,thirdTop120⟩,
    ⟨_,_,_,_,_,thirdZero121,thirdTop121⟩,
    ⟨_,_,_,_,_,thirdZero122,thirdTop122⟩,
    by simp⟩

#print axioms thirdEnds177
end Erdos151.Cap21.Paired
