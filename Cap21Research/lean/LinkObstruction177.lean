import Link177
import LinkTerminal
import ClientObstruction177

/-! The weighted link inequality excludes every price vector at the
    obstruction cell. Earlier fits still work at zero link price. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live.Link
open Erdos151.Cap19 (Bounds)

theorem link_payment {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (h : jointLink n D L U) (a : Offer) (w : Prices) : profilePaid n D L U a w.strong :=
  extend_profile Erdos151.PriceCheck.Paired.Live.Link.cut w.links
    (r:=w.base.strong) (client_payment h.1 a w.base) h.2

#print axioms link_payment

theorem linkObstruction {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (h : jointLink n D L U) (a : Offer) (w : Prices) (l : Bounds) :
    ¬ Fits (atOrder n) a w 94 35 (-20) l := by
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  unfold Fits
  rw [Prices.rule,if_pos low]
  have pay := link_payment h a w
  exact obstructionBy h.1.1.1 a w.strong l pay

#print axioms linkObstruction
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live.Link (Prices)

theorem linkObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Link.Fits (problem 177) a w 94 35 (-20) l :=
  linkObstruction linkWitness177 a w l

theorem linkRejects177 (d : PriceCheck.Paired.Live.Link.Direction) :
    PriceCheck.Paired.Live.Link.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => linkObstruction177 _ _ _ (PriceCheck.Paired.Live.Link.sound ok)

theorem linkNotCovered177 : ¬ PriceCheck.Paired.Live.Link.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact linkObstruction177 a w l fit

theorem linkCovered178 : PriceCheck.Paired.Live.Link.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := clientCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Link.lift fit⟩

#print axioms linkObstruction177
#print axioms linkRejects177
#print axioms linkNotCovered177
#print axioms linkCovered178
end Erdos151.Cap21.Paired
