import FringeDual
import EightPrices

/-! Price the exact degree-eight nonlive mass in addition to H. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap19 (Bounds)
open Layers (Branch)
open Fork (Support Prices)

variable {b : Branch} {f : Support} {h t n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    {z : CutRow} {a : Offer} {w : Prices} {l : Bounds} {credit : ℕ} {rate price : ℤ}

theorem eightPaid {r : HostRule} (paid : hostPaid n D L U a r)
    (eq : eightMass L U = D*t) (price : ℤ) :
    hostPaid n D L U a (Eight.adjust r t price) := by
  have scale (V : Entries) :
      tally L V (fun x d u => price * Eight.indicator x d u) = price * tally L V Eight.indicator := by
    induction V with
    | nil => simp [tally]
    | cons u us ih =>
      simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      cases e : (stayRows L)[u.1.index]? <;> simp; ring
  unfold eightMass at eq
  unfold hostPaid at paid ⊢
  simp only [Eight.adjust,tally_add,scale,eq]
  linear_combination paid

theorem eightFunding (a : Offer) (w : Prices) (rate price : ℤ)
    (profile : jointEight b f h t n D L U w.base.base.base.base.base.base.base.base.base.sharp)
    (budget : w.required ≤ a.b.paid) :
    hostPaid n D L U a (Eight.adjust
      (Fringe.adjust (w.rule b f (atOrder n) (-20)) h rate) t price) :=
  eightPaid (fringePaid (forkFunding a w profile.1.1.1 budget) profile.1.2 rate) profile.2 price

theorem jointEight.live {sharp : Bool} (profile : jointEight b f h t n D L U sharp) :
    jointLive n D L U :=
  profile.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem eightObstruction (unit : firstUnit D L z)
    (profile : jointEight b f h t n D L U w.base.base.base.base.base.base.base.base.base.sharp) :
    ¬ Eight.Fits b f h t z (atOrder n) a w rate price 94 35 (-20) l credit := by
  intro fit
  exact obstructionByColumns unit profile.live (eightFunding a w rate price profile fit.funded) fit.toColumns

#print axioms eightPaid
#print axioms eightFunding
#print axioms jointEight.live
#print axioms eightObstruction
end Erdos151.Cap21.Limit.LiveCell
