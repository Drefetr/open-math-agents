import BareProfiles
import BarePrices

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap19 (Bounds)
open Layers (Branch)
open Fork (Support Prices)

variable {b : Branch} {f : Support} {h t X n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    {z : CutRow} {a : Offer} {w : Prices} {l : Bounds} {credit : ℕ} {rate price fee : ℤ}

theorem barePaid {r : HostRule} (paid : hostPaid n D L U a r)
    (eq : tally L U (fun _ _ l => l.loss) = D*X) (fee : ℤ) :
    hostPaid n D L U a (Bare.adjust r X fee) := by
  have scale (V : Entries) :
      tally L V (fun _ _ u => fee * u.loss) = fee * tally L V (fun _ _ u => u.loss) := by
    induction V with
    | nil => simp [tally]
    | cons u us ih =>
      simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      cases e : (stayRows L)[u.1.index]? <;> simp; ring
  unfold hostPaid at paid ⊢
  simp only [Bare.adjust,tally_add,scale,eq]
  linear_combination paid

theorem bareFunding (a : Offer) (w : Prices) (rate price fee : ℤ)
    (profile : jointBare b f h t X n D L U w.base.base.base.base.base.base.base.base.base.sharp)
    (budget : w.required ≤ a.b.paid) :
    hostPaid n D L U a (Bare.rule w b f (atOrder n) (-20) h t X rate price fee) :=
  barePaid (eightFunding a w rate price profile.1 budget) profile.loss fee

theorem bareObstruction (unit : firstUnit D L z)
    (profile : jointBare b f h t X n D L U w.base.base.base.base.base.base.base.base.base.sharp) :
    ¬ Bare.Fits b f h t X z (atOrder n) a w rate price fee 94 35 (-20) l credit := by
  intro fit
  exact obstructionByColumns unit profile.1.live
    (bareFunding a w rate price fee profile fit.funded) fit.toColumns

#print axioms barePaid
#print axioms bareFunding
#print axioms bareObstruction
end Erdos151.Cap21.Limit.LiveCell
