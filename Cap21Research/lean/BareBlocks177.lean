import EightObstruction177
import BareProfiles

/-! Reuse the same 34 assignments, with the exact deletion crossing
    computed on each host list. No interpolation is required. -/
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

theorem allBare177 : ∀ t ∈ eightBlocks, backsZero t := by
  simp only [eightBlocks,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨
    ⟨_,_,_,eightBlock01_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock02_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock03_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock04_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock05_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock06_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock07_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock08_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock09_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock10_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock11_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock12_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock13_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock14_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock15_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock16_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock17_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock18_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock19_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock20_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock21_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock22_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock23_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock24_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock25_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock26_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock27_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock28_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock29_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock30_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock31_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock32_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock33_data,by decide +kernel⟩,
    ⟨_,_,_,eightBlock34_data,by decide +kernel⟩,
    by simp⟩

variable {b : Branch} {f : Support}

theorem bareProfile177 (vb : b.valid 35) (ok : retained f b) :
    let h := Fringe.floor b f
    Eight.valid 94 35 b f h (38-h) ∧
    ∃ D L U, firstUnit D L (First.root f) ∧
      ∀ sharp, jointBare b f h (38-h) 0 177 D L U sharp := by
  have tests := List.all_eq_true.mp (List.all_eq_true.mp eightGrid177.2.2 f (Fork.mem_choices f))
    b (Layers.mem_branches.mpr vb)
  obtain ⟨found,valid⟩ := Bool.and_eq_true_iff.mp tests
  have yes : eightBlocks.any (fun t => t.contains b f) :=
    (beq_iff_eq.mp found).symm.trans ok
  obtain ⟨t,mem,hit⟩ := List.any_eq_true.mp yes
  simp only [ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at valid
  exact ⟨valid,(allBare177 t mem).profile hit⟩

#print axioms allBare177
#print axioms bareProfile177
end Erdos151.Cap21.Paired
