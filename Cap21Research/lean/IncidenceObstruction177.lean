import Incidence177
import IncidenceTerminal
import LinkObstruction177

/-! The weighted incidence inequality excludes every price vector at the
    obstruction cell. Earlier fits still work at zero incidence price. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live.Incidence
open Erdos151.Cap19 (Bounds)

theorem incidence_payment {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (a : Offer) (w : Prices) (h : jointIncidence n D L U w.sharp) :
    profilePaid n D L U a w.strong :=
  extend_profile (Erdos151.PriceCheck.Paired.Live.Incidence.cut w.sharp) w.rate
    (r:=w.base.strong) (link_payment h.1 a w.base) h.2

#print axioms incidence_payment

theorem incidenceObstruction {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (a : Offer) (w : Prices) (h : jointIncidence n D L U w.sharp) (l : Bounds) :
    ¬ Fits (atOrder n) a w 94 35 (-20) l := by
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  unfold Fits
  rw [Prices.rule,if_pos low]
  have pay := incidence_payment a w h
  exact obstructionBy h.1.1.1.1 a w.strong l pay

#print axioms incidenceObstruction
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live.Incidence (Prices)

theorem incidenceObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Incidence.Fits (problem 177) a w 94 35 (-20) l :=
  incidenceObstruction a w (incidenceBoth177 w.sharp) l

theorem incidenceRejects177 (d : PriceCheck.Paired.Live.Incidence.Direction) :
    PriceCheck.Paired.Live.Incidence.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => incidenceObstruction177 _ _ _ (PriceCheck.Paired.Live.Incidence.sound ok)

theorem incidenceNotCovered177 : ¬ PriceCheck.Paired.Live.Incidence.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact incidenceObstruction177 a w l fit

theorem incidenceCovered178 : PriceCheck.Paired.Live.Incidence.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := linkCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Incidence.lift fit⟩

#print axioms incidenceObstruction177
#print axioms incidenceRejects177
#print axioms incidenceNotCovered177
#print axioms incidenceCovered178
end Erdos151.Cap21.Paired
