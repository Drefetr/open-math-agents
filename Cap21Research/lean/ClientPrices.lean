import IntrinsicPrices

/-! Add one nonnegative price for the effective-client inequality.
    V = N - 1 counts survivors. The row sum plus the last contribution
    is T₁₀ + 2V + 3Z - J₈, so the target is 41. -/
namespace Erdos151.PriceCheck.Paired.Live.Client
open Erdos151.Cap19 (Bounds)

def weight (u : Label) : ℤ :=
  (if u.extra = 2 then u.onSet else 0) + 2*u.onSet -
    (if u.extra = 0 then u.link else 0)

def lastWeight (e : ℤ) : ℤ := (if e = 2 then 1 else 0) + 3*e

structure Prices where
  base : Sharp.Prices
  clients : ℕ

def Prices.strong (w : Prices) : Rule where
  gain u := w.base.strong.gain u + (w.clients:ℤ)*weight u
  final e := w.base.strong.final e + (w.clients:ℤ)*lastWeight e
  bonus p := w.base.strong.bonus p + (w.clients:ℤ)*41

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : Rule :=
  if m + 2*p.width ≤ 6 then w.strong else w.base.base.rule

theorem reward_eq (a : Offer) (w : Prices) (x d u) :
    w.strong.reward a x d u = w.base.strong.reward a x d u + (w.clients:ℤ)*weight u := by
  unfold Rule.reward Prices.strong
  dsimp only
  ring

abbrev Fits (p : Model) (a : Offer) (w : Prices) (s k : ℕ) (m : ℤ) (l : Bounds) :=
  Priced p a (w.rule p m) s k m l

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a w l, Fits p a w s k m l

theorem lift {p : Model} {a : Offer} {r : Sharp.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Sharp.Fits p a r s k m l) : Fits p a ⟨r,0⟩ s k m l := by
  have eq : (Prices.mk r 0).rule p m = r.rule p m := by
    simp [Prices.rule,Prices.strong,Sharp.Prices.rule]
  unfold Fits
  rw [eq]
  exact h

structure Direction where
  b : Erdos151.Cap19.Bid
  crossing : ℕ
  prices : Prices

def Direction.quote (d : Direction) (p : Model) (m : ℤ) : Exact.Direction :=
  ⟨d.b,d.crossing,d.prices.rule p m⟩

def accepts (p : Model) (d : Direction) (s k : ℕ) (m : ℤ) : Bool :=
  Exact.accepts p (d.quote p m) s k m

theorem sound {p : Model} {d : Direction} {s k : ℕ} {m : ℤ} (h : accepts p d s k m) :
    Fits p (Exact.offer p (d.quote p m) k m) d.prices s k m
      (Exact.price p (d.quote p m) s k m) :=
  Exact.sound h

#print axioms lift
#print axioms sound
end Erdos151.PriceCheck.Paired.Live.Client
