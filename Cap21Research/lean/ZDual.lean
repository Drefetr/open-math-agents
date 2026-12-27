import ZProfile177
import ZPrices
import BareDual

namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap19 (Bounds)
open Layers (Branch)
open Fork (Support Prices)
open At178 (ws_plus hostSum_eq)

variable {b : Branch} {f : Support} {h t X Z n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    {z : CutRow} {a : Offer} {w : Prices} {l : Bounds} {credit : ℕ} {rate price fee tax : ℤ}

theorem zPaid {r : HostRule} (paid : hostPaid n D L U a r)
    (eq : highMass L = D*Z) (tax : ℤ) :
    hostPaid n D L U a (ZCount.adjust r Z tax) := by
  have split : (fun y : Sample => if y.gone then r.overflow y.e + tax * Fork.high y.e else 0) =
      (fun y => (if y.gone then r.overflow y.e else 0) +
        tax * (if y.gone then Fork.high y.e else 0)) := by
    funext y
    by_cases g : y.gone <;> simp [g]
  have total : ws (withTags L (tags U)) (fun y => if y.gone then Fork.high y.e else 0) = D*Z := by
    rw [hostSum_eq L (tags U) (by rintro ⟨role,_,_,_,_⟩; cases role <;>
      simp [Sample.graph,Sample.gone])]
    exact eq
  unfold hostPaid at paid ⊢
  dsimp only [ZCount.adjust]
  rw [ws_plus,split,ws_plus,Seven.ws_mul,total]
  rw [ws_plus] at paid
  linear_combination paid

theorem zFunding (a : Offer) (w : Prices) (rate price fee tax : ℤ)
    (profile : jointZ b f h t X Z n D L U w.base.base.base.base.base.base.base.base.base.sharp)
    (budget : w.required ≤ a.b.paid) :
    hostPaid n D L U a (ZCount.rule w b f (atOrder n) (-20) h t X Z rate price fee tax) :=
  zPaid (bareFunding a w rate price fee profile.1 budget) profile.2 tax

theorem zObstruction (unit : firstUnit D L z)
    (profile : jointZ b f h t X Z n D L U w.base.base.base.base.base.base.base.base.base.sharp) :
    ¬ ZCount.Fits b f h t X Z z (atOrder n) a w rate price fee tax 94 35 (-20) l credit := by
  intro fit
  exact obstructionByColumns unit profile.1.1.live
    (zFunding a w rate price fee tax profile fit.funded) fit.toColumns

#print axioms zPaid
#print axioms zFunding
#print axioms zObstruction
end Erdos151.Cap21.Limit.LiveCell
