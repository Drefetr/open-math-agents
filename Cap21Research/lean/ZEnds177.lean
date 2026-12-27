import Spectrum177
import ZInterval177
import ZBlock01_177
import ZBlock02_177
import ZBlock03_177
import ZBlock04_177
import ZBlock05_177
import ZBlock06_177
import ZBlock07_177
import ZBlock08_177
import ZBlock09_177
import ZBlock10_177
import ZBlock11_177
import ZBlock12_177
import ZBlock13_177
import ZBlock14_177
import ZBlock15_177
import ZBlock16_177
import ZBlock17_177
import ZBlock18_177
import ZBlock19_177
import ZBlock20_177
import ZBlock21_177
import ZBlock22_177
import ZBlock23_177
import ZBlock24_177
import ZBlock25_177
import ZBlock26_177
import ZBlock27_177
import ZBlock28_177
import ZBlock29_177
import ZBlock30_177
import ZBlock31_177

/-! All positive high-excess flags have profiles with one high deletion
    at both crossing endpoints, with H and A fixed within the branch. -/
namespace Erdos151.Cap21.Limit.High
open Erdos151.PriceCheck.Paired.Live
open Maximum
set_option maxHeartbeats 0
set_option maxRecDepth 131072

def backed (p : Point) : Prop :=
  ∃ h a, Fixed p.pair p.flags h a 0 1 ∧ Fixed p.pair p.flags h a p.bound 1

theorem allHigh : ∀ p ∈ points.filter (fun t => t.flags.high), backed p := by
  change ∀ p ∈ [point10,point11,point12,point13,point14,point15,point16,point17,
    point18,point19,point69,point70,point71,point72,point73,point74,
    point75,point76,point77,point78,point79,point80,point81,point82,
    point83,point84,point85,point86,point87,point88,point89,point90,
    point91,point92,point93,point94,point95,point96,point97,point98,
    point99,point100,point101,point102,point103,point104,point105,point106,
    point107,point108,point109,point110,point111,point112,point113,point114,
    point115,point116,point117,point118,point119], backed p
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨⟨_,_,zZero10,zTop10⟩,
    ⟨_,_,zZero11,zTop11⟩,
    ⟨_,_,zZero12,zTop12⟩,
    ⟨_,_,zZero13,zTop13⟩,
    ⟨_,_,zZero14,zTop14⟩,
    ⟨_,_,zZero15,zTop15⟩,
    ⟨_,_,zZero16,zTop16⟩,
    ⟨_,_,zZero17,zTop17⟩,
    ⟨_,_,zZero18,zTop18⟩,
    ⟨_,_,zZero19,zTop19⟩,
    ⟨_,_,zZero69,zTop69⟩,
    ⟨_,_,zZero70,zTop70⟩,
    ⟨_,_,zZero71,zTop71⟩,
    ⟨_,_,zZero72,zTop72⟩,
    ⟨_,_,zZero73,zTop73⟩,
    ⟨_,_,zZero74,zTop74⟩,
    ⟨_,_,zZero75,zTop75⟩,
    ⟨_,_,zZero76,zTop76⟩,
    ⟨_,_,zZero77,zTop77⟩,
    ⟨_,_,zZero78,zTop78⟩,
    ⟨_,_,zZero79,zTop79⟩,
    ⟨_,_,zZero80,zTop80⟩,
    ⟨_,_,zZero81,zTop81⟩,
    ⟨_,_,zZero82,zTop82⟩,
    ⟨_,_,zZero83,zTop83⟩,
    ⟨_,_,zZero84,zTop84⟩,
    ⟨_,_,zZero85,zTop85⟩,
    ⟨_,_,zZero86,zTop86⟩,
    ⟨_,_,zZero87,zTop87⟩,
    ⟨_,_,zZero88,zTop88⟩,
    ⟨_,_,zZero89,zTop89⟩,
    ⟨_,_,zZero90,zTop90⟩,
    ⟨_,_,zZero91,zTop91⟩,
    ⟨_,_,zZero92,zTop92⟩,
    ⟨_,_,zZero93,zTop93⟩,
    ⟨_,_,zZero94,zTop94⟩,
    ⟨_,_,zZero95,zTop95⟩,
    ⟨_,_,zZero96,zTop96⟩,
    ⟨_,_,zZero97,zTop97⟩,
    ⟨_,_,zZero98,zTop98⟩,
    ⟨_,_,zZero99,zTop99⟩,
    ⟨_,_,zZero100,zTop100⟩,
    ⟨_,_,zZero101,zTop101⟩,
    ⟨_,_,zZero102,zTop102⟩,
    ⟨_,_,zZero103,zTop103⟩,
    ⟨_,_,zZero104,zTop104⟩,
    ⟨_,_,zZero105,zTop105⟩,
    ⟨_,_,zZero106,zTop106⟩,
    ⟨_,_,zZero107,zTop107⟩,
    ⟨_,_,zZero108,zTop108⟩,
    ⟨_,_,zZero109,zTop109⟩,
    ⟨_,_,zZero110,zTop110⟩,
    ⟨_,_,zZero111,zTop111⟩,
    ⟨_,_,zZero112,zTop112⟩,
    ⟨_,_,zZero113,zTop113⟩,
    ⟨_,_,zZero114,zTop114⟩,
    ⟨_,_,zZero115,zTop115⟩,
    ⟨_,_,zZero116,zTop116⟩,
    ⟨_,_,zZero117,zTop117⟩,
    ⟨_,_,zZero118,zTop118⟩,
    ⟨_,_,zZero119,zTop119⟩,
    by simp⟩

#print axioms allHigh
end Erdos151.Cap21.Limit.High
