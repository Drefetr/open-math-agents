import InitialPrices

/-! Add a second list of independent crossing rates. The two lists
    share the paid-price budget with all earlier tests. -/
namespace Erdos151.PriceCheck.Paired.Live.Five
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)
open Components (boundary lost)
open Initial (Fee Threshold)

def gain (r : Threshold) (x : CutRow) (d : ℤ) (u : Label) :=
  2*((r.val:ℤ)*boundary x d u - 5*lost x d u)

def overflow (r : Threshold) (e : ℤ) := 10*max 0 (8+e-r.val)

def reserve (cs : List Fee) := (cs.map fun c => c.rate*(c.threshold.val+5)).sum

def bonuses (cs : List Fee) (x : CutRow) (d : ℤ) (u : Label) :=
  (cs.map fun c => (c.rate:ℤ)*gain c.threshold x d u).sum

def overflows (cs : List Fee) (e : ℤ) :=
  (cs.map fun c => (c.rate:ℤ)*overflow c.threshold e).sum

structure Prices where
  base : Initial.Prices
  fees : List Fee

def Prices.required (w : Prices) := w.base.required + reserve w.fees

def Prices.reduced (w : Prices) (a : Offer) : Offer :=
  {a with b := {a.b with paid := a.b.paid - reserve w.fees}}

def Prices.combine (w : Prices) (r : Rule) : HostRule :=
  let h := w.base.combine r
  ⟨fun a x d u => h.reward (w.reduced a) x d u + bonuses w.fees x d u,
    h.final, fun e => h.overflow e + overflows w.fees e, h.bonus⟩

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : HostRule :=
  w.combine (w.base.base.base.rule p m)

theorem credit {w : Prices} {a : Offer} (h : w.required ≤ a.b.paid) (v : ℤ) :
    w.base.required ≤ (w.reduced a).b.paid ∧
    ((w.reduced a).b.paid:ℤ)*v + (reserve w.fees:ℤ)*v = (a.b.paid:ℤ)*v := by
  unfold Prices.required at h
  simp only [Prices.reduced,Nat.cast_sub (show reserve w.fees ≤ a.b.paid by omega)]
  exact ⟨by omega,by ring⟩

structure Fits (p : Model) (a : Offer) (w : Prices) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop
    extends HostPriced p a (w.rule p m) s k m l where
  funded : w.required ≤ a.b.paid

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a w l, Fits p a w s k m l

theorem lift {p : Model} {a : Offer} {r : Initial.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Initial.Fits p a r s k m l) : Fits p a ⟨r,[]⟩ s k m l := by
  have eq : (Prices.mk r []).rule p m = r.rule p m := by
    simp [Prices.rule,Prices.combine,Prices.reduced,
      Initial.Prices.rule,bonuses,overflows,reserve]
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
end Erdos151.PriceCheck.Paired.Live.Five
