import Exits177
import InitialDual
import ComponentObstruction177

/-! A single assignment pays all funded combinations at the pinned cell.
    The generator also includes the old directions at zero new rates. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live (HostPriced)
open Erdos151.PriceCheck.Paired.Live.Initial

theorem exitObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Initial.Fits (problem 177) a w 94 35 (-20) l :=
  exitsObstruction a w (L:=ExitSix177Hosts) (U:=ExitSix177Entries) (D:=4)
    ⟨⟨excessBoth177 exitSixWitness177.1.1 w.base.base.base.sharp,exitSixWitness177.1.2⟩,
      exitSixWitness177.2⟩ l

theorem exitRejects177 (d : PriceCheck.Paired.Live.Initial.Direction) :
    PriceCheck.Paired.Live.Initial.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => exitObstruction177 _ _ _ (PriceCheck.Paired.Live.Initial.sound ok)

theorem exitNotCovered177 : ¬ PriceCheck.Paired.Live.Initial.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact exitObstruction177 a w l fit

theorem exitCovered178 : PriceCheck.Paired.Live.Initial.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := componentCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Initial.lift fit⟩

#print axioms exitObstruction177
#print axioms exitRejects177
#print axioms exitNotCovered177
#print axioms exitCovered178
end Erdos151.Cap21.Paired
