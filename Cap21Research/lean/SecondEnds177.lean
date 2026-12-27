import SecondGrid177
import SecondInterval
import ZPrices
import SecondBlock01_177
import SecondBlock02_177
import SecondBlock03_177
import SecondBlock04_177
import SecondBlock05_177
import SecondBlock06_177
import SecondBlock07_177
import SecondBlock08_177
import SecondBlock09_177
import SecondBlock10_177
import SecondBlock11_177
import SecondBlock12_177
import SecondBlock13_177
import SecondBlock14_177
import SecondBlock15_177
import SecondBlock16_177
import SecondBlock17_177
import SecondBlock18_177
import SecondBlock19_177
import SecondBlock20_177
import SecondBlock21_177
import SecondBlock22_177
import SecondBlock23_177
import SecondBlock24_177
import SecondBlock25_177
import SecondBlock26_177
import SecondBlock27_177
import SecondBlock28_177
import SecondBlock29_177
import SecondBlock30_177
import SecondBlock31_177
import SecondBlock32_177
import SecondBlock33_177
import SecondBlock34_177
import SecondBlock35_177
import SecondBlock36_177
import SecondBlock37_177
import SecondBlock38_177
import SecondBlock39_177
import SecondBlock40_177
import SecondBlock41_177
import SecondBlock42_177
import SecondBlock43_177
import SecondBlock44_177
import SecondBlock45_177
import SecondBlock46_177
import SecondBlock47_177
import SecondBlock48_177
import SecondBlock49_177
import SecondBlock50_177
import SecondBlock51_177
import SecondBlock52_177
import SecondBlock53_177
import SecondBlock54_177
import SecondBlock55_177
import SecondBlock56_177
import SecondBlock57_177
import SecondBlock58_177
import SecondBlock59_177
import SecondBlock60_177
import SecondBlock61_177

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.StepTwo
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def twoEnds (p : Point) :=
  ∃ h a v, Fixed p.pair p.flags h a 0 (ZCount.least p.flags) (First.root p.flags) v ∧
    Fixed p.pair p.flags h a p.bound (ZCount.least p.flags) (First.root p.flags) v

theorem secondEnds177 : ∀ p ∈ secondEnds, twoEnds p := by
  simp only [secondEnds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  unfold twoEnds
  exact ⟨⟨_,_,_,secondZero1,secondTop1⟩,
    ⟨_,_,_,secondZero2,secondTop2⟩,
    ⟨_,_,_,secondZero3,secondTop3⟩,
    ⟨_,_,_,secondZero4,secondTop4⟩,
    ⟨_,_,_,secondZero5,secondTop5⟩,
    ⟨_,_,_,secondZero6,secondTop6⟩,
    ⟨_,_,_,secondZero7,secondTop7⟩,
    ⟨_,_,_,secondZero8,secondTop8⟩,
    ⟨_,_,_,secondZero9,secondTop9⟩,
    ⟨_,_,_,secondZero11,secondTop11⟩,
    ⟨_,_,_,secondZero12,secondTop12⟩,
    ⟨_,_,_,secondZero13,secondTop13⟩,
    ⟨_,_,_,secondZero14,secondTop14⟩,
    ⟨_,_,_,secondZero15,secondTop15⟩,
    ⟨_,_,_,secondZero16,secondTop16⟩,
    ⟨_,_,_,secondZero17,secondTop17⟩,
    ⟨_,_,_,secondZero18,secondTop18⟩,
    ⟨_,_,_,secondZero19,secondTop19⟩,
    ⟨_,_,_,secondZero20,secondTop20⟩,
    ⟨_,_,_,secondZero21,secondTop21⟩,
    ⟨_,_,_,secondZero22,secondTop22⟩,
    ⟨_,_,_,secondZero23,secondTop23⟩,
    ⟨_,_,_,secondZero24,secondTop24⟩,
    ⟨_,_,_,secondZero25,secondTop25⟩,
    ⟨_,_,_,secondZero26,secondTop26⟩,
    ⟨_,_,_,secondZero27,secondTop27⟩,
    ⟨_,_,_,secondTop28,secondTop28⟩,
    ⟨_,_,_,secondZero29,secondTop29⟩,
    ⟨_,_,_,secondZero30,secondTop30⟩,
    ⟨_,_,_,secondZero31,secondTop31⟩,
    ⟨_,_,_,secondZero32,secondTop32⟩,
    ⟨_,_,_,secondZero33,secondTop33⟩,
    ⟨_,_,_,secondZero34,secondTop34⟩,
    ⟨_,_,_,secondZero35,secondTop35⟩,
    ⟨_,_,_,secondZero36,secondTop36⟩,
    ⟨_,_,_,secondZero37,secondTop37⟩,
    ⟨_,_,_,secondZero38,secondTop38⟩,
    ⟨_,_,_,secondZero39,secondTop39⟩,
    ⟨_,_,_,secondZero40,secondTop40⟩,
    ⟨_,_,_,secondZero41,secondTop41⟩,
    ⟨_,_,_,secondZero42,secondTop42⟩,
    ⟨_,_,_,secondZero43,secondTop43⟩,
    ⟨_,_,_,secondZero44,secondTop44⟩,
    ⟨_,_,_,secondZero45,secondTop45⟩,
    ⟨_,_,_,secondZero46,secondTop46⟩,
    ⟨_,_,_,secondZero47,secondTop47⟩,
    ⟨_,_,_,secondZero48,secondTop48⟩,
    ⟨_,_,_,secondZero49,secondTop49⟩,
    ⟨_,_,_,secondTop50,secondTop50⟩,
    ⟨_,_,_,secondZero51,secondTop51⟩,
    ⟨_,_,_,secondZero52,secondTop52⟩,
    ⟨_,_,_,secondZero53,secondTop53⟩,
    ⟨_,_,_,secondZero54,secondTop54⟩,
    ⟨_,_,_,secondZero55,secondTop55⟩,
    ⟨_,_,_,secondZero56,secondTop56⟩,
    ⟨_,_,_,secondZero57,secondTop57⟩,
    ⟨_,_,_,secondZero58,secondTop58⟩,
    ⟨_,_,_,secondZero59,secondTop59⟩,
    ⟨_,_,_,secondZero60,secondTop60⟩,
    ⟨_,_,_,secondZero61,secondTop61⟩,
    ⟨_,_,_,secondZero62,secondTop62⟩,
    ⟨_,_,_,secondZero63,secondTop63⟩,
    ⟨_,_,_,secondZero64,secondTop64⟩,
    ⟨_,_,_,secondZero65,secondTop65⟩,
    ⟨_,_,_,secondZero66,secondTop66⟩,
    ⟨_,_,_,secondZero67,secondTop67⟩,
    ⟨_,_,_,secondZero68,secondTop68⟩,
    ⟨_,_,_,secondZero69,secondTop69⟩,
    ⟨_,_,_,secondZero70,secondTop70⟩,
    ⟨_,_,_,secondZero71,secondTop71⟩,
    ⟨_,_,_,secondZero72,secondTop72⟩,
    ⟨_,_,_,secondZero73,secondTop73⟩,
    ⟨_,_,_,secondZero74,secondTop74⟩,
    ⟨_,_,_,secondZero75,secondTop75⟩,
    ⟨_,_,_,secondZero76,secondTop76⟩,
    ⟨_,_,_,secondZero77,secondTop77⟩,
    ⟨_,_,_,secondZero78,secondTop78⟩,
    ⟨_,_,_,secondZero79,secondTop79⟩,
    ⟨_,_,_,secondZero80,secondTop80⟩,
    ⟨_,_,_,secondZero81,secondTop81⟩,
    ⟨_,_,_,secondZero82,secondTop82⟩,
    ⟨_,_,_,secondZero83,secondTop83⟩,
    ⟨_,_,_,secondZero84,secondTop84⟩,
    ⟨_,_,_,secondZero85,secondTop85⟩,
    ⟨_,_,_,secondZero86,secondTop86⟩,
    ⟨_,_,_,secondZero87,secondTop87⟩,
    ⟨_,_,_,secondZero88,secondTop88⟩,
    ⟨_,_,_,secondZero89,secondTop89⟩,
    ⟨_,_,_,secondZero90,secondTop90⟩,
    ⟨_,_,_,secondZero91,secondTop91⟩,
    ⟨_,_,_,secondZero92,secondTop92⟩,
    ⟨_,_,_,secondZero93,secondTop93⟩,
    ⟨_,_,_,secondZero94,secondTop94⟩,
    ⟨_,_,_,secondZero95,secondTop95⟩,
    ⟨_,_,_,secondZero96,secondTop96⟩,
    ⟨_,_,_,secondZero97,secondTop97⟩,
    ⟨_,_,_,secondZero98,secondTop98⟩,
    ⟨_,_,_,secondZero99,secondTop99⟩,
    ⟨_,_,_,secondZero100,secondTop100⟩,
    ⟨_,_,_,secondZero101,secondTop101⟩,
    ⟨_,_,_,secondZero102,secondTop102⟩,
    ⟨_,_,_,secondZero103,secondTop103⟩,
    ⟨_,_,_,secondZero104,secondTop104⟩,
    ⟨_,_,_,secondZero105,secondTop105⟩,
    ⟨_,_,_,secondZero106,secondTop106⟩,
    ⟨_,_,_,secondZero107,secondTop107⟩,
    ⟨_,_,_,secondZero108,secondTop108⟩,
    ⟨_,_,_,secondZero109,secondTop109⟩,
    ⟨_,_,_,secondZero110,secondTop110⟩,
    ⟨_,_,_,secondZero111,secondTop111⟩,
    ⟨_,_,_,secondZero112,secondTop112⟩,
    ⟨_,_,_,secondZero113,secondTop113⟩,
    ⟨_,_,_,secondZero114,secondTop114⟩,
    ⟨_,_,_,secondZero115,secondTop115⟩,
    ⟨_,_,_,secondZero116,secondTop116⟩,
    ⟨_,_,_,secondZero117,secondTop117⟩,
    ⟨_,_,_,secondZero118,secondTop118⟩,
    ⟨_,_,_,secondZero119,secondTop119⟩,
    ⟨_,_,_,secondZero120,secondTop120⟩,
    ⟨_,_,_,secondZero121,secondTop121⟩,
    ⟨_,_,_,secondZero122,secondTop122⟩,
    by simp⟩

#print axioms secondEnds177
end Erdos151.Cap21.Paired
