import Excess177
import ExcessTerminal
import IncidenceObstruction177

/-! The weighted excess inequality excludes every price vector at the
    obstruction cell. Earlier fits still work at zero excess price. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live.Excess
open Erdos151.Cap19 (Bounds)

theorem excess_payment {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (a : Offer) (w : Prices) (h : jointExcess n D L U w.base.sharp) :
    profilePaid n D L U a w.strong :=
  extend_profile Erdos151.PriceCheck.Paired.Live.Excess.cut w.rate
    (r:=w.base.strong) (incidence_payment a w.base h.1) h.2

#print axioms excess_payment

theorem excessObstruction {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (a : Offer) (w : Prices) (h : jointExcess n D L U w.base.sharp) (l : Bounds) :
    ¬ Fits (atOrder n) a w 94 35 (-20) l := by
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  unfold Fits
  rw [Prices.rule,if_pos low]
  have pay := excess_payment a w h
  exact obstructionBy h.1.1.1.1.1 a w.strong l pay

#print axioms excessObstruction
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live.Excess (Prices)

theorem excessObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Excess.Fits (problem 177) a w 94 35 (-20) l :=
  excessObstruction a w (excessBoth177 excessHighWitness177 w.base.sharp) l

theorem excessRejects177 (d : PriceCheck.Paired.Live.Excess.Direction) :
    PriceCheck.Paired.Live.Excess.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => excessObstruction177 _ _ _ (PriceCheck.Paired.Live.Excess.sound ok)

theorem excessNotCovered177 : ¬ PriceCheck.Paired.Live.Excess.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact excessObstruction177 a w l fit

theorem excessCovered178 : PriceCheck.Paired.Live.Excess.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := incidenceCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Excess.lift fit⟩

#print axioms excessObstruction177
#print axioms excessRejects177
#print axioms excessNotCovered177
#print axioms excessCovered178
end Erdos151.Cap21.Paired
