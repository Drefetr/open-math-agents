import FringeBlock01_177
import FringeBlock02_177
import FringeBlock03_177
import FringeBlock04_177
import FringeBlock05_177
import FringeBlock06_177
import FringeBlock07_177
import FringeBlock08_177
import FringeBlock09_177
import FringeBlock10_177
import FringeBlock11_177
import FirstObstruction177
import FringeDual
import FringeGenerator
import FringeTrial
import FringeRepair177

/-! The old 123 branches each have a checked assignment at the
    smallest possible integral broad-only count. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch branches)
open Fork (Support Prices choices)
open Fringe (Block)
open Erdos151.Cap19 (Bounds)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def fringeBlocks : List Block := [
  block01,block02,block03,block04,block05,block06,
  block07,block08,block09,block10,block11,block12,
  block13,block14,block15,block16,block17,block18,
  block19,block20,block21,block22,block23,block24,
  block25,block26,block27,block28,block29,block30,
  block31,block32,block33]

theorem allBacked177 : ∀ t ∈ fringeBlocks, backed t := by
  simp only [fringeBlocks,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨block01_ok,block02_ok,block03_ok,block04_ok,block05_ok,
    block06_ok,block07_ok,block08_ok,block09_ok,block10_ok,
    block11_ok,block12_ok,block13_ok,block14_ok,block15_ok,
    block16_ok,block17_ok,block18_ok,block19_ok,block20_ok,
    block21_ok,block22_ok,block23_ok,block24_ok,block25_ok,
    block26_ok,block27_ok,block28_ok,block29_ok,block30_ok,
    block31_ok,block32_ok,block33_ok,by simp⟩

def fringeCount (h : ℕ) :=
  (choices.map fun f => ((branches 35).filter fun b =>
    First.region f b && decide (Fringe.floor b f = h)).length).sum

theorem fringeHistogram177 :
    (List.range 9).map fringeCount = [20,38,16,14,12,10,8,4,1] := by
  decide +kernel

theorem fringeGrid177 :
    (choices.all fun f => (branches 35).all fun b =>
      (First.region f b == fringeBlocks.any (fun t => t.contains b f)) &&
      (!First.region f b || decide (Fringe.valid 94 35 b f (Fringe.floor b f) ∧
        Fringe.floor b f ≤ 8))) = true := by
  decide +kernel

variable {b : Branch} {f : Support}

theorem fringeProfile177 (vb : b.valid 35) (ok : First.region f b) :
    Fringe.valid 94 35 b f (Fringe.floor b f) ∧
    ∃ D L U, firstUnit D L (First.root f) ∧
      ∀ sharp, jointFringe b f (Fringe.floor b f) 177 D L U sharp := by
  have tests := List.all_eq_true.mp (List.all_eq_true.mp fringeGrid177 f (Fork.mem_choices f))
    b (Layers.mem_branches.mpr vb)
  obtain ⟨found,valid⟩ := Bool.and_eq_true_iff.mp tests
  have yes : fringeBlocks.any (fun t => t.contains b f) :=
    (beq_iff_eq.mp found).symm.trans ok
  obtain ⟨t,mem,hit⟩ := List.any_eq_true.mp yes
  simp only [ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at valid
  exact ⟨valid.1,(allBacked177 t mem).profile hit⟩

/-- Minimum over all host weights and all first hosts, in either mode. -/
theorem fringeMinimum177 (vb : b.valid 35) (ok : First.region f b) (sharp : Bool) :
    IsLeast {h : ℕ | ∃ D L U, jointFringe b f h 177 D L U sharp} (Fringe.floor b f) := by
  obtain ⟨_,D,L,U,_,profile⟩ := fringeProfile177 vb ok
  refine ⟨⟨D,L,U,profile sharp⟩,?_⟩
  rintro h ⟨_,_,_,witness⟩
  exact witness.lower

theorem fringeObstruction177 (vb : b.valid 35) (ok : First.region f b)
    (a : PriceCheck.Paired.Offer) (w : Prices) (rate : ℤ) (l : Bounds) (c : ℕ) :
    ¬ Fringe.Fits b f (Fringe.floor b f) (First.root f) (problem 177)
        a w rate 94 35 (-20) l c := by
  obtain ⟨_,_,_,_,unit,all⟩ := fringeProfile177 vb ok
  exact fringeObstruction unit (all _)

/-- One swap on the old denominator-64 data already blocks this cell. -/
theorem fringeCell177 : ¬ Fringe.Cell (problem 177) 94 35 (-20) := by
  intro h
  rw [Fringe.Cell,if_neg (by decide)] at h
  let f : Support := ⟨true,false⟩
  obtain ⟨_,_,_,_,_,fit⟩ := h ⟨3,4⟩ (by unfold Branch.valid; decide)
    f 1 (by decide) _ (firstCandidate177 f)
  exact fringeObstruction firstLive177.1.2 (swapProfile177 (b:=⟨3,4⟩) (by decide) _) fit

theorem fringeCheck177 (old first : List Fork.Direction) (ds : List Fringe.Direction) :
    Fringe.checkCell (problem 177) old first ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => fringeCell177 (Fringe.checkCell_sound ok)

theorem fringeNotCovered177 : ¬ Fringe.Covered (problem 177) := by
  intro h
  exact fringeCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem fringeCovered178 : Fringe.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Fringe.inherit_cell (firstCovered178 s k lo hi m bot top)

#print axioms allBacked177
#print axioms fringeHistogram177
#print axioms fringeGrid177
#print axioms fringeProfile177
#print axioms fringeMinimum177
#print axioms fringeObstruction177
#print axioms fringeCell177
#print axioms fringeCheck177
#print axioms fringeNotCovered177
#print axioms fringeCovered178
end Erdos151.Cap21.Paired
