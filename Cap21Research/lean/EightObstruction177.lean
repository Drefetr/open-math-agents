import EightBlock01_177
import EightBlock02_177
import EightBlock03_177
import EightBlock04_177
import EightBlock05_177
import EightBlock06_177
import EightBlock07_177
import EightBlock08_177
import EightBlock09_177
import EightBlock10_177
import EightBlock11_177
import EightBlock12_177
import EightExclusion177
import FringeObstruction177
import EightGenerator
import EightRepair177
import EightTrial

/-! Exact classification within the 123 first-deletion branches. -/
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

def eightBlocks : List Block := [
  eightBlock01,eightBlock02,eightBlock03,eightBlock04,eightBlock05,eightBlock06,
  eightBlock07,eightBlock08,eightBlock09,eightBlock10,eightBlock11,eightBlock12,
  eightBlock13,eightBlock14,eightBlock15,eightBlock16,eightBlock17,eightBlock18,
  eightBlock19,eightBlock20,eightBlock21,eightBlock22,eightBlock23,eightBlock24,
  eightBlock25,eightBlock26,eightBlock27,eightBlock28,eightBlock29,eightBlock30,
  eightBlock31,eightBlock32,eightBlock33,eightBlock34]

theorem allEight177 : ∀ t ∈ eightBlocks, backs38 t := by
  simp only [eightBlocks,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
  exact ⟨eightBlock01_ok,eightBlock02_ok,eightBlock03_ok,eightBlock04_ok,
    eightBlock05_ok,eightBlock06_ok,eightBlock07_ok,eightBlock08_ok,
    eightBlock09_ok,eightBlock10_ok,eightBlock11_ok,eightBlock12_ok,
    eightBlock13_ok,eightBlock14_ok,eightBlock15_ok,eightBlock16_ok,
    eightBlock17_ok,eightBlock18_ok,eightBlock19_ok,eightBlock20_ok,
    eightBlock21_ok,eightBlock22_ok,eightBlock23_ok,eightBlock24_ok,
    eightBlock25_ok,eightBlock26_ok,eightBlock27_ok,eightBlock28_ok,
    eightBlock29_ok,eightBlock30_ok,eightBlock31_ok,eightBlock32_ok,
    eightBlock33_ok,eightBlock34_ok,by simp⟩

def retained (f : Support) (b : Branch) :=
  First.region f b && !(b == EightScreen.branch && f == EightScreen.flags)

theorem eightGrid177 :
    (choices.map fun f => ((branches 35).filter (retained f)).length) = [10,10,51,51] ∧
    ((branches 35).filter fun b => choices.any fun f => retained f b).length = 52 ∧
    (choices.all fun f => (branches 35).all fun b =>
      (retained f b == eightBlocks.any (fun t => t.contains b f)) &&
      (!retained f b || decide (Eight.valid 94 35 b f (Fringe.floor b f)
        (38-Fringe.floor b f)))) = true := by
  decide +kernel

variable {b : Branch} {f : Support}

theorem eightProfile177 (vb : b.valid 35) (ok : retained f b) :
    let h := Fringe.floor b f
    Eight.valid 94 35 b f h (38-h) ∧
    ∃ D L U, firstUnit D L (First.root f) ∧
      ∀ sharp, jointEight b f h (38-h) 177 D L U sharp := by
  have tests := List.all_eq_true.mp (List.all_eq_true.mp eightGrid177.2.2 f (Fork.mem_choices f))
    b (Layers.mem_branches.mpr vb)
  obtain ⟨found,valid⟩ := Bool.and_eq_true_iff.mp tests
  have yes : eightBlocks.any (fun t => t.contains b f) :=
    (beq_iff_eq.mp found).symm.trans ok
  obtain ⟨t,mem,hit⟩ := List.any_eq_true.mp yes
  simp only [ok,Bool.not_true,Bool.false_or,decide_eq_true_eq] at valid
  exact ⟨valid,(allEight177 t mem).profile hit⟩

/-- No denominator limit and no prescribed first host. -/
theorem eightClassification177 (vb : b.valid 35) (region : First.region f b) (sharp : Bool) :
    (∃ h a D L U, jointEight b f h a 177 D L U sharp) ↔
      ¬(b = EightScreen.branch ∧ f = EightScreen.flags) := by
  constructor
  · rintro ⟨h,a,D,L,U,ok⟩ ⟨rfl,rfl⟩
    exact EightScreen.noJoint177 sharp h a D L U ok
  · intro keep
    have h : retained f b := by
      simp [retained, region]
      exact not_and_or.mp keep
    obtain ⟨_,_,_,_,_,profile⟩ := eightProfile177 vb h
    exact ⟨_,_,_,_,_,profile sharp⟩

theorem eightMinimum177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    IsLeast {h : ℕ | ∃ a D L U, jointEight b f h a 177 D L U sharp} (Fringe.floor b f) := by
  obtain ⟨_,D,L,U,_,profile⟩ := eightProfile177 vb ok
  refine ⟨⟨_,D,L,U,profile sharp⟩,?_⟩
  rintro h ⟨_,_,_,_,witness⟩
  exact witness.1.lower

theorem eightObstruction177 (vb : b.valid 35) (ok : retained f b)
    (o : PriceCheck.Paired.Offer) (w : Prices) (rate price : ℤ) (l : Bounds) (c : ℕ) :
    let h := Fringe.floor b f
    ¬ Eight.Fits b f h (38-h) (First.root f) (problem 177)
        o w rate price 94 35 (-20) l c := by
  obtain ⟨_,_,_,_,unit,all⟩ := eightProfile177 vb ok
  exact eightObstruction unit (all _)

theorem eightCell177 : ¬ Eight.Cell (problem 177) 94 35 (-20) := by
  intro h
  rw [Eight.Cell,if_neg (by decide)] at h
  let f : Support := ⟨true,false⟩
  obtain ⟨_,_,_,_,_,_,fit⟩ := h ⟨3,4⟩ (by unfold Branch.valid; decide)
    f 1 37 (by decide) _ (firstCandidate177 f)
  obtain ⟨unit,ok⟩ := wholeProfile177 (b:=⟨3,4⟩) (by decide)
  exact eightObstruction unit (ok _) fit

theorem eightCheck177 (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (ds : List Eight.Direction) :
    Eight.checkCell (problem 177) old first prior ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => eightCell177 (Eight.checkCell_sound ok)

theorem eightNotCovered177 : ¬ Eight.Covered (problem 177) := by
  intro h
  exact eightCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem eightCovered178 : Eight.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact Eight.inherit_cell (fringeCovered178 s k lo hi m bot top)

#print axioms allEight177
#print axioms eightGrid177
#print axioms eightProfile177
#print axioms eightClassification177
#print axioms eightMinimum177
#print axioms eightObstruction177
#print axioms eightCell177
#print axioms eightCheck177
#print axioms eightNotCovered177
#print axioms eightCovered178
end Erdos151.Cap21.Paired
