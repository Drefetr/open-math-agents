import LinkPrices

/-! At H ≤ 6 add the incidence price to all earlier prices. -/
namespace Erdos151.PriceCheck.Paired.Live.Incidence
open Erdos151.Cap19 (Bounds)

/-- E + 12T₁₀ + 16V ≥ 384, raised to 386 by the eight-link census. -/
def cut (sharp : Bool) : TenCut :=
  { tens := 12, count := 16, excess := 0, energy := 1, contacts := 0,
    target := if sharp then 386 else 384 }

structure Prices where
  base : Link.Prices
  rate : ℕ
  sharp : Bool

def Prices.strong (w : Prices) : Rule := (cut w.sharp).extend w.base.strong w.rate

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : Rule :=
  if m + 2*p.width ≤ 6 then w.strong else w.base.base.base.base.rule

abbrev Fits (p : Model) (a : Offer) (w : Prices) (s k : ℕ) (m : ℤ) (l : Bounds) :=
  Priced p a (w.rule p m) s k m l

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a w l, Fits p a w s k m l

theorem lift {p : Model} {a : Offer} {r : Link.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Link.Fits p a r s k m l) : Fits p a ⟨r,0,true⟩ s k m l := by
  have eq : (Prices.mk r 0 true).rule p m = r.rule p m := by
    simp [Prices.rule,Prices.strong,Link.Prices.rule]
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
end Erdos151.PriceCheck.Paired.Live.Incidence
