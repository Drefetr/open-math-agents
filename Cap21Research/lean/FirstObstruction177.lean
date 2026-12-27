import ForkObstruction177
import FirstDiagnostics177
import FirstDual
import FirstGenerator
import FirstHull
import First00_177
import First01_177
import First10_177
import First11_177

/-! One whole maximizing host throughout each support polygon.
    An offer may depend on that choice as well as both counts. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch branches)
open Erdos151.PriceCheck.Paired.Live.Fork (Support Prices choices)
open Erdos151.PriceCheck.Paired.Live.First
open Erdos151.Cap19 (Bounds)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def firstCount (f : Support) := ((branches 35).filter (region f)).length

theorem firstGrid177 :
    choices.map firstCount = [10,10,51,52] ∧
    ((branches 35).filter fun b => choices.any fun f => region f b).length = 52 ∧
    (choices.all fun f => (branches 35).all fun b => !(region f b) ||
      PriceCheck.Paired.Live.Fork.region f b) = true := by
  decide +kernel

theorem firstCandidate177 (f : Support) : Candidate (problem 177) (-20) (root f) := by
  obtain ⟨i,j⟩ := f
  cases i <;> cases j <;> unfold Candidate PriceCheck.Model.valid <;> decide

theorem firstProfile177 {f : Support} {c : Branch} (hc : c ∈ vertices f) :
    ∃ D L U, firstChecks c f D L U := by
  obtain ⟨h,z⟩ := f
  cases h <;> cases z
  · simp [vertices,roof,last] at hc
    repeat' (rcases hc with rfl|hc)
    all_goals first
      | exact ⟨_,_,_,first00_1_1⟩
      | exact ⟨_,_,_,first00_10_10⟩
  · simp [vertices,roof,last] at hc
    repeat' (rcases hc with rfl|hc)
    all_goals first
      | exact ⟨_,_,_,first01_1_1⟩
      | exact ⟨_,_,_,first01_10_10⟩
  · simp [vertices,roof,last] at hc
    repeat' (rcases hc with rfl|hc)
    all_goals first
      | exact ⟨_,_,_,first10_1_1⟩
      | exact ⟨_,_,_,first10_10_10⟩
      | exact ⟨_,_,_,first10_4_10⟩
      | exact ⟨_,_,_,first10_2_9⟩
      | exact ⟨_,_,_,first10_1_8⟩
  · simp [vertices,roof,last] at hc
    repeat' (rcases hc with rfl|hc)
    all_goals first
      | exact ⟨_,_,_,first11_1_1⟩
      | exact ⟨_,_,_,first11_10_10⟩
      | exact ⟨_,_,_,first11_4_10⟩
      | exact ⟨_,_,_,first11_1_9⟩

theorem firstObstruction177 {b : Branch} {f : Support} (ok : region f b)
    (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) (c : ℕ) :
    ¬ PriceCheck.Paired.Live.First.Fits b f (root f) (problem 177) a w 94 35 (-20) l c := by
  intro fit
  obtain ⟨_,hc,other⟩ := fits_vertex ok fit
  obtain ⟨_,_,_,h⟩ := firstProfile177 hc
  exact firstObstruction h.2 (h.1.all _) other

theorem firstCell177 : ¬ Cell (problem 177) 94 35 (-20) := by
  intro h
  rw [Cell,if_neg (by decide)] at h
  let f : Support := ⟨false,false⟩
  obtain ⟨_,_,_,_,fit⟩ := h ⟨1,1⟩ (by unfold Branch.valid; decide) f _ (firstCandidate177 f)
  exact firstObstruction first00_1_1.2 (first00_1_1.1.all _) fit

theorem firstNotCovered177 : ¬ PriceCheck.Paired.Live.First.Covered (problem 177) := by
  intro h
  exact firstCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem firstCovered178 : PriceCheck.Paired.Live.First.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact inherit_cell (forkCovered178 s k lo hi m bot top)

theorem firstCheck177 (old ds : List PriceCheck.Paired.Live.Fork.Direction) :
    checkCell (problem 177) old ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => firstCell177 (checkCell_sound ok)

theorem firstRoots177 : (roots (problem 177) (-20)).length = 2267 := by decide +kernel

#print axioms firstRoots177
#print axioms firstCheck177
#print axioms firstGrid177
#print axioms firstCandidate177
#print axioms firstProfile177
#print axioms firstObstruction177
#print axioms firstCell177
#print axioms firstNotCovered177
#print axioms firstCovered178
end Erdos151.Cap21.Paired
