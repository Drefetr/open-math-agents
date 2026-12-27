import Component177
import ComponentGenerator
import ComponentDual
import ExcessBarrier177

/-! The reweighted high-excess assignment pays every finite combination
    of component prices and every earlier price at the same cell. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live (HostPriced)
open Erdos151.PriceCheck.Paired.Live.Components

theorem componentObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Components.Fits (problem 177) a w 94 35 (-20) l :=
  componentObstruction a w (L:=ComponentHigh177Hosts) (U:=ComponentHigh177Entries) (D:=4)
    ⟨excessBoth177 componentHighWitness177.1 w.base.base.sharp,componentHighWitness177.2⟩ l

theorem componentRejects177 (d : PriceCheck.Paired.Live.Components.Direction) :
    PriceCheck.Paired.Live.Components.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => componentObstruction177 _ _ _ (PriceCheck.Paired.Live.Components.sound ok)

theorem componentNotCovered177 : ¬ PriceCheck.Paired.Live.Components.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact componentObstruction177 a w l fit

theorem componentCovered178 : PriceCheck.Paired.Live.Components.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := excessCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Components.lift fit⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem componentCoordinates177 :
    tally ComponentHigh177Hosts ComponentHigh177Entries (fun _ _ u => u.extra) +
      lastExtra ComponentHigh177Hosts = 120 ∧
    tally ComponentHigh177Hosts ComponentHigh177Entries (fun _ _ u => u.onSet) = 76 := by
  decide +kernel

/-- Additional linear inequalities on (N,E) that hold at (20,30)
    cannot rescue the cell, even with all the component charges. -/
theorem componentBarrier177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds)
    (ps : List ExcessLine) (admitHigh : ∀ p ∈ ps, p.c ≤ 30*p.a)
    (funded : share w.charges ≤ a.b.paid) :
    ¬ HostPriced (problem 177) a (withComponents w (addLines w.base.strong ps)) 94 35 (-20) l := by
  have h := excessBoth177 componentHighWitness177.1 w.base.base.sharp
  have paid := excess_payment (w.reduced a) w.base h
  exact componentBy h.1.1.1.1.1 componentHighWitness177.2
    (payLinesAtHigh componentCoordinates177.1 componentCoordinates177.2 _ _ ps paid admitHigh)
    funded l

#print axioms componentObstruction177
#print axioms componentRejects177
#print axioms componentNotCovered177
#print axioms componentCovered178
#print axioms componentCoordinates177
#print axioms componentBarrier177
end Erdos151.Cap21.Paired
