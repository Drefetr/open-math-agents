import ExitObstruction177
import Five177
import FiveDual

/-! A single assignment pays all funded combinations at the pinned cell.
    The generator also includes the old directions at zero new rates. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live (HostPriced)
open Erdos151.PriceCheck.Paired.Live.Five

theorem fiveObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Five.Fits (problem 177) a w 94 35 (-20) l :=
  fiveObstruction a w (L:=FiveSix177Hosts) (U:=FiveSix177Entries) (D:=4)
    ⟨⟨⟨excessBoth177 fiveSixWitness177.1.1.1 w.base.base.base.base.sharp,
        fiveSixWitness177.1.1.2⟩,fiveSixWitness177.1.2⟩,fiveSixWitness177.2⟩ l

theorem fiveRejects177 (d : PriceCheck.Paired.Live.Five.Direction) :
    PriceCheck.Paired.Live.Five.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => fiveObstruction177 _ _ _ (PriceCheck.Paired.Live.Five.sound ok)

theorem fiveNotCovered177 : ¬ PriceCheck.Paired.Live.Five.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact fiveObstruction177 a w l fit

theorem fiveCovered178 : PriceCheck.Paired.Live.Five.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := exitCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Five.lift fit⟩

#print axioms fiveObstruction177
#print axioms fiveRejects177
#print axioms fiveNotCovered177
#print axioms fiveCovered178
end Erdos151.Cap21.Paired
