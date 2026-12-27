import ForkSmall177
import SharedObstruction177
import ForkHull
import ForkDual
import Fork00_177
import Fork01_177
import Fork10_177
import Fork11_177

/-! A price obstruction on each support region. Only the count targets
    vary within a region, so the same price would have to fit a vertex. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch branches)
open Erdos151.PriceCheck.Paired.Live.Fork
open Erdos151.Cap19 (Bounds)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def surviving (f : Support) := ((branches 35).filter (region f)).length

theorem forkGrid177 :
    choices.map surviving = [14,11,111,67] ∧
    ((branches 35).filter fun b => choices.any fun f => region f b).length = 111 ∧
    ((branches 35).all fun b => !(choices.any fun f => region f b) ||
      PriceCheck.Paired.Live.Shared.region b) = true := by
  decide +kernel

theorem forkProfile177 {f : Support} {c : Branch} (hc : c ∈ vertices f) :
    ∃ D L U, ∀ sharp, jointFork c f 177 D L U sharp := by
  obtain ⟨h,z⟩ := f
  cases h <;> cases z
  · simp [vertices,roof,last] at hc
    repeat' (rcases hc with rfl|hc)
    all_goals first
      | exact ⟨_,_,_,fork00_1_1.all⟩
      | exact ⟨_,_,_,fork00_14_14.all⟩
  · simp [vertices,roof,last] at hc
    repeat' (rcases hc with rfl|hc)
    all_goals first
      | exact ⟨_,_,_,fork01_1_1.all⟩
      | exact ⟨_,_,_,fork01_11_11.all⟩
  · simp [vertices,roof,last] at hc
    repeat' (rcases hc with rfl|hc)
    all_goals first
      | exact ⟨_,_,_,fork10_1_1.all⟩
      | exact ⟨_,_,_,fork10_14_14.all⟩
      | exact ⟨_,_,_,fork10_14_15.all⟩
      | exact ⟨_,_,_,fork10_7_15.all⟩
      | exact ⟨_,_,_,fork10_2_14.all⟩
      | exact ⟨_,_,_,fork10_1_12.all⟩
  · simp [vertices,roof,last] at hc
    repeat' (rcases hc with rfl|hc)
    all_goals first
      | exact ⟨_,_,_,fork11_1_1.all⟩
      | exact ⟨_,_,_,fork11_11_11.all⟩
      | exact ⟨_,_,_,fork11_11_12.all⟩
      | exact ⟨_,_,_,fork11_9_12.all⟩
      | exact ⟨_,_,_,fork11_3_11.all⟩
      | exact ⟨_,_,_,fork11_1_10.all⟩

theorem forkObstruction177 {b : Branch} {f : Support} (ok : region f b)
    (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Fork.Fits b f (problem 177) a w 94 35 (-20) l := by
  intro fit
  obtain ⟨_,hc,other⟩ := fits_vertex ok fit
  obtain ⟨_,_,_,h⟩ := forkProfile177 hc
  exact forkObstruction a w (h _) l other

theorem forkRejects177 (d : PriceCheck.Paired.Live.Fork.Direction) (ok : region d.support d.branch) :
    accepts (problem 177) d 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun h => forkObstruction177 ok _ _ _ (sound h)

theorem forkCell177 : ¬ Cell (problem 177) 94 35 (-20) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h ⟨3,4⟩ (by unfold Branch.valid; decide) ⟨true,false⟩
  exact forkObstruction a w (fringe34.all _) l fit

theorem forkCheck177 (scalar : List PriceCheck.Paired.Live.Stage.Direction)
    (old : List PriceCheck.Paired.Live.Shared.Direction)
    (ds : List PriceCheck.Paired.Live.Fork.Direction) :
    checkCell (problem 177) scalar old ds 94 35 (-20) = false :=
  Bool.eq_false_iff.mpr fun ok => forkCell177 (checkCell_sound ok)

theorem forkNotCovered177 : ¬ PriceCheck.Paired.Live.Fork.Covered (problem 177) := by
  intro h
  exact forkCell177 (h 94 35 (by decide) (by decide) (-20) (by decide) (by decide))

theorem forkCovered178 : PriceCheck.Paired.Live.Fork.Covered (problem 178) := by
  intro s k lo hi m bot top
  exact inherit_cell (sharedCovered178 s k lo hi m bot top)

#print axioms forkGrid177
#print axioms forkProfile177
#print axioms forkObstruction177
#print axioms forkRejects177
#print axioms forkCell177
#print axioms forkCheck177
#print axioms forkNotCovered177
#print axioms forkCovered178
end Erdos151.Cap21.Paired
