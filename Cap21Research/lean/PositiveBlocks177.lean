import PositiveBlock01_177
import PositiveBlock02_177
import PositiveBlock03_177
import PositiveBlock04_177
import PositiveBlock05_177
import PositiveBlock06_177
import PositiveBlock07_177
import PositiveBlock08_177
import PositiveBlock09_177
import PositiveBlock10_177
import PositiveBlock11_177
import PositiveBlock12_177
import BareObstruction177

/-! Positive X at minimum H. The finite membership check runs over
    all four support flags and all 703 ordered layer pairs. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch branches)
open Fork (Support Prices choices)
open Fringe (Block)
open Erdos151.Cap19 (Bounds)
open Erdos151.Cap21.Limit

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def positiveBlocks : List Block := [
  positiveBlock01,positiveBlock02,positiveBlock03,positiveBlock04,positiveBlock05,positiveBlock06,
  positiveBlock07,positiveBlock08,positiveBlock09,positiveBlock10,positiveBlock11,positiveBlock12,
  positiveBlock13,positiveBlock14,positiveBlock15,positiveBlock16,positiveBlock17,positiveBlock18,
  positiveBlock19,positiveBlock20,positiveBlock21,positiveBlock22,positiveBlock23,positiveBlock24,
  positiveBlock25,positiveBlock26,positiveBlock27,positiveBlock28,positiveBlock29,positiveBlock30,
  positiveBlock31,positiveBlock32,positiveBlock33,positiveBlock34,positiveBlock35,positiveBlock36]

theorem allPositive177 : ∀ t ∈ positiveBlocks, backsOne t := by
  simp only [positiveBlocks,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨positiveBlock01_ok,positiveBlock02_ok,positiveBlock03_ok,positiveBlock04_ok,
    positiveBlock05_ok,positiveBlock06_ok,positiveBlock07_ok,positiveBlock08_ok,
    positiveBlock09_ok,positiveBlock10_ok,positiveBlock11_ok,positiveBlock12_ok,
    positiveBlock13_ok,positiveBlock14_ok,positiveBlock15_ok,positiveBlock16_ok,
    positiveBlock17_ok,positiveBlock18_ok,positiveBlock19_ok,positiveBlock20_ok,
    positiveBlock21_ok,positiveBlock22_ok,positiveBlock23_ok,positiveBlock24_ok,
    positiveBlock25_ok,positiveBlock26_ok,positiveBlock27_ok,positiveBlock28_ok,
    positiveBlock29_ok,positiveBlock30_ok,positiveBlock31_ok,positiveBlock32_ok,
    positiveBlock33_ok,positiveBlock34_ok,positiveBlock35_ok,positiveBlock36_ok,by simp⟩


/-- The three branches that allow only zero bare crossings. -/
def dryOnly (f : Support) (b : Branch) :=
  (f == ⟨false,false⟩ && b == ⟨10,10⟩) ||
    (f == ⟨true,false⟩ && (b == ⟨1,8⟩ || b == ⟨4,10⟩))

def positive (f : Support) (b : Branch) :=
  retained f b && !dryOnly f b

theorem positiveGrid177 :
    (choices.map fun f => ((branches 35).filter (positive f)).length) = [9,10,49,51] ∧
    ((branches 35).filter fun b => choices.any fun f => positive f b).length = 51 ∧
    (choices.all fun f => (branches 35).all fun b =>
      (positive f b == positiveBlocks.any (fun t => t.contains b f)) &&
      (!positive f b || decide (Eight.valid 94 35 b f (Fringe.floor b f)
        (38-Fringe.floor b f)))) = true := by
  decide +kernel

variable {b : Branch} {f : Support}

theorem positiveProfile177 (vb : b.valid 35) (ok : positive f b) :
    let h := Fringe.floor b f
    Eight.valid 94 35 b f h (38-h) ∧
    ∃ D L U, firstUnit D L (First.root f) ∧
      ∀ sharp, jointBare b f h (38-h) 1 177 D L U sharp := by
  have tests := List.all_eq_true.mp (List.all_eq_true.mp positiveGrid177.2.2 f (Fork.mem_choices f))
    b (Layers.mem_branches.mpr vb)
  obtain ⟨found,valid⟩ := Bool.and_eq_true_iff.mp tests
  have yes : positiveBlocks.any (fun t => t.contains b f) :=
    (beq_iff_eq.mp found).symm.trans ok
  obtain ⟨t,mem,hit⟩ := List.any_eq_true.mp yes
  simp only [ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at valid
  exact ⟨valid,(allPositive177 t mem).profile hit⟩


#print axioms allPositive177
#print axioms positiveGrid177
#print axioms positiveProfile177
end Erdos151.Cap21.Paired
