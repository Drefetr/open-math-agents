import HostRule
import ComponentTrial
import ExcessPrices

/-! Each component price uses the original survivor host and attached
    degree pair, and charges overflow on every deletion. The old rule
    receives only the unreserved part of the missed-contact budget. -/
namespace Erdos151.PriceCheck.Paired.Live.Components
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)

structure Charge where
  threshold : Threshold
  rate : ℕ

def share (cs : List Charge) := (cs.map fun c => c.rate*(19+coeff c.threshold)).sum

def extraGain (cs : List Charge) (x : CutRow) (d : ℤ) (u : Label) : ℤ :=
  (cs.map fun c => (c.rate:ℤ)*(2*gain c.threshold x d u)).sum

def extraO (cs : List Charge) (e : ℤ) : ℤ :=
  (cs.map fun c => (c.rate:ℤ)*(38*overflow c.threshold e)).sum

structure Prices where
  base : Excess.Prices
  charges : List Charge

def Prices.reduced (w : Prices) (a : Offer) : Offer :=
  {a with b := {a.b with paid := a.b.paid - share w.charges}}

def Prices.reward (w : Prices) (p : Model) (m : ℤ) (a : Offer) (x : CutRow) (d : ℤ) (u : Label) :=
  (w.base.rule p m).reward (w.reduced a) x d u + extraGain w.charges x d u

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : HostRule :=
  ⟨w.reward p m, (w.base.rule p m).final, extraO w.charges, (w.base.rule p m).bonus⟩

abbrev Prices.deletion (w : Prices) (p : Model) (m : ℤ) := (w.rule p m).deletion

theorem credit {w : Prices} {a : Offer} (h : share w.charges ≤ a.b.paid) (v : ℤ) :
    ((w.reduced a).b.paid:ℤ)*v + (share w.charges:ℤ)*v = (a.b.paid:ℤ)*v := by
  rw [← add_mul]
  simp [Prices.reduced,Nat.cast_sub h]

structure Fits (p : Model) (a : Offer) (w : Prices) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop
    extends HostPriced p a (w.rule p m) s k m l where
  funded : share w.charges ≤ a.b.paid

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a w l, Fits p a w s k m l

theorem lift {p : Model} {a : Offer} {r : Excess.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Excess.Fits p a r s k m l) : Fits p a ⟨r,[]⟩ s k m l := by
  have eq : (Prices.mk r []).rule p m = (r.rule p m).hostRule := by
    simp [Prices.rule,Rule.hostRule,funext_iff,Prices.reward,Prices.reduced,extraGain,extraO,share]
  exact ⟨eq.symm ▸ h.host,Nat.zero_le _⟩

#print axioms credit
#print axioms lift
end Erdos151.PriceCheck.Paired.Live.Components
