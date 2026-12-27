import NineTrial

/-! Price the live link inequality on the attached rows. Both the
    degree-nine choice and the rowwise minimum are available. -/
namespace Erdos151.PriceCheck.Paired.Live.Stage
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)
open Nine (Selector selectedLoss selectedSize selectedBoundary selectedExcess)

def chosen (auto : Bool) (x : CutRow) (d : ℤ) (l : Label) : Bool :=
  decide (l.onSet = 0) &&
    if auto then decide (marked x d l.loss ≤ 8) else decide (x.q ≤ 9)

def gain (auto : Bool) (x : CutRow) (d : ℤ) (l : Label) : ℤ :=
  let f := chosen auto
  2*(6*selectedSize f x d l + selectedBoundary f x d l +
    9*selectedExcess f x d l - 9*selectedLoss f x d l)

/-- On a nonlive row the two possible contributions before doubling
    are 9g - 66 and g. The former is smaller exactly for g ≤ 8. -/
theorem minimum_gain (x : CutRow) (d : ℤ) (l : Label) (off : l.onSet = 0)
    (link : l.link = 0) (extra : l.extra = 0) :
    gain true x d l = 2*min (9*marked x d l.loss - 66) (marked x d l.loss) := by
  simp only [gain,selectedSize,selectedLoss,selectedBoundary,selectedExcess,
    chosen,off,link,extra,decide_true,Bool.true_and,if_true,decide_eq_true_eq]
  split <;> omega

structure Fee where
  test : Bool
  rate : ℕ

def reserve (cs : List Fee) := (cs.map fun c => c.rate*10).sum

def bonuses (cs : List Fee) (x : CutRow) (d : ℤ) (u : Label) :=
  (cs.map fun c => (c.rate:ℤ)*gain c.test x d u).sum

structure Prices where
  base : Nine.Prices
  fees : List Fee

def Prices.required (w : Prices) := w.base.required + reserve w.fees

def Prices.reduced (w : Prices) (a : Offer) : Offer :=
  {a with b := {a.b with paid := a.b.paid - reserve w.fees}}

def Prices.combine (w : Prices) (r : Rule) : HostRule :=
  let h := w.base.combine r
  ⟨fun a x d u => h.reward (w.reduced a) x d u + bonuses w.fees x d u,
    h.final, h.overflow, h.bonus⟩

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : HostRule :=
  w.combine (w.base.base.base.base.base.rule p m)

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

theorem lift {p : Model} {a : Offer} {r : Nine.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Nine.Fits p a r s k m l) : Fits p a ⟨r,[]⟩ s k m l := by
  have eq : (Prices.mk r []).rule p m = r.rule p m := by
    simp [Prices.rule,Prices.combine,Prices.reduced,
      Nine.Prices.rule,bonuses,reserve]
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

#print axioms minimum_gain
#print axioms credit
#print axioms lift
#print axioms sound
end Erdos151.PriceCheck.Paired.Live.Stage
