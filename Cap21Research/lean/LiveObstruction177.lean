import LiveDual
import LiveGenerator
import LiveTerminal
import Live177
import Obstruction177

/-! The order-177 obstruction persists when the reserve counts live
    survivors with attached degrees, losses, contacts and excess. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)

theorem liveObstruction177 (a : PriceCheck.Paired.Offer) (r : PriceCheck.Paired.Live.Rates)
    (l : Bounds) : ¬ PriceCheck.Paired.Live.Fits (problem 177) a r 94 35 (-20) l :=
  obstruction witness177 a r l

theorem liveRejects177 (d : PriceCheck.Paired.Live.Direction) :
    PriceCheck.Paired.Live.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => liveObstruction177 _ _ _ (PriceCheck.Paired.Live.sound ok)

theorem liveNotCovered177 : ¬ PriceCheck.Paired.Live.Covered (problem 177) := by
  intro h
  obtain ⟨a,r,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact liveObstruction177 a r l fit

theorem liveCovered178 : PriceCheck.Paired.Live.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,l,fit⟩ := pairedCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.lift fit⟩

#print axioms liveObstruction177
#print axioms liveRejects177
#print axioms liveNotCovered177
#print axioms liveCovered178
end Erdos151.Cap21.Paired
