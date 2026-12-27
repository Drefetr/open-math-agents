import HostGenerator
import ComponentPrices

/-! The initial-link price uses the original attached rows. Each unit
    reserves five units of the price on twice the missed contacts. -/
namespace Erdos151.PriceCheck.Paired.Live.Initial
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)
open Components (units boundary lost extraO extraGain share)

def gain (x : CutRow) (d : ℤ) (u : Label) :=
  6*units x d u + boundary x d u - 9*lost x d u

/-- At caps up to 23 these thresholds include every possible value of
    8 + deletion excess. Larger thresholds cannot reduce the right side. -/
abbrev Threshold := Fin 24

structure Fee where
  threshold : Threshold
  rate : ℕ

def crossingGain (r : Threshold) (x : CutRow) (d : ℤ) (u : Label) :=
  2*((r.val:ℤ)*boundary x d u - 4*lost x d u)

def crossOver (r : Threshold) (e : ℤ) := 8*max 0 (8+e-r.val)

def reserve (cs : List Fee) := (cs.map fun c => c.rate*(c.threshold.val+4)).sum

def bonuses (cs : List Fee) (x : CutRow) (d : ℤ) (u : Label) :=
  (cs.map fun c => (c.rate:ℤ)*crossingGain c.threshold x d u).sum

def overflows (cs : List Fee) (e : ℤ) :=
  (cs.map fun c => (c.rate:ℤ)*crossOver c.threshold e).sum

structure Prices where
  base : Components.Prices
  rate : ℕ
  fees : List Fee

def Prices.required (w : Prices) := share w.base.charges + 5*w.rate + reserve w.fees

def Prices.reduced (w : Prices) (a : Offer) : Offer :=
  {a with b := {a.b with paid := a.b.paid - w.required}}

def Prices.combine (w : Prices) (r : Rule) : HostRule :=
  ⟨fun a x d u => r.reward (w.reduced a) x d u + extraGain w.base.charges x d u +
    (w.rate:ℤ)*gain x d u + bonuses w.fees x d u,
    r.final, fun e => extraO w.base.charges e + overflows w.fees e, r.bonus⟩

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : HostRule :=
  w.combine (w.base.base.rule p m)

theorem credit {w : Prices} {a : Offer} (h : w.required ≤ a.b.paid) (v : ℤ) :
    ((w.reduced a).b.paid:ℤ)*v + (share w.base.charges:ℤ)*v + (w.rate:ℤ)*(5*v) +
      (reserve w.fees:ℤ)*v =
      (a.b.paid:ℤ)*v := by
  simp only [Prices.reduced,Nat.cast_sub h]
  simp only [Prices.required,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

structure Fits (p : Model) (a : Offer) (w : Prices) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop
    extends HostPriced p a (w.rule p m) s k m l where
  funded : w.required ≤ a.b.paid

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a w l, Fits p a w s k m l

theorem lift {p : Model} {a : Offer} {r : Components.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Components.Fits p a r s k m l) : Fits p a ⟨r,0,[]⟩ s k m l := by
  have eq : (Prices.mk r 0 []).rule p m = r.rule p m := by
    simp [Prices.rule,Prices.combine,Prices.reduced,Prices.required,
      Components.Prices.rule,bonuses,overflows,reserve]
    rfl
  exact ⟨eq.symm ▸ h.toHostPriced,by simpa [Prices.required,reserve] using h.funded⟩

structure Direction where
  b : Bid
  crossing : ℕ
  rates : Prices

def Direction.scalar (a : Direction) (p : Model) (m : ℤ) : HostScalar.Direction :=
  ⟨a.b,a.crossing,a.rates.rule p m,a.rates.required⟩

def accepts (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) :=
  HostScalar.accepts p (a.scalar p m) s k m

theorem sound {p : Model} {a : Direction} {s k : ℕ} {m : ℤ} (ok : accepts p a s k m) :
    Fits p (HostScalar.offer p (a.scalar p m) k m) a.rates s k m
      (HostScalar.price p (a.scalar p m) s k m) := by
  obtain ⟨fit,budget⟩ := HostScalar.sound (p:=p) (a:=a.scalar p m) (s:=s) (k:=k) (m:=m) rfl ok
  exact ⟨fit,budget⟩

#print axioms credit
#print axioms lift
#print axioms sound
end Erdos151.PriceCheck.Paired.Live.Initial
