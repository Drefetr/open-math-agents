import ClientPrices

/-! At H ≤ 6 add the target-65 link price to all earlier prices. -/
namespace Erdos151.PriceCheck.Paired.Live.Link
open Erdos151.Cap19 (Bounds)

/-- 2T₁₀ + 3V + 8Z - J₈ ≥ 65 where V counts survivors. -/
def cut : TenCut := { tens := 2, count := 3, excess := 8, target := 65 }

structure Prices where
  base : Client.Prices
  links : ℕ

def Prices.strong (w : Prices) : Rule := cut.extend w.base.strong w.links

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : Rule :=
  if m + 2*p.width ≤ 6 then w.strong else w.base.base.base.rule

abbrev Fits (p : Model) (a : Offer) (w : Prices) (s k : ℕ) (m : ℤ) (l : Bounds) :=
  Priced p a (w.rule p m) s k m l

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a w l, Fits p a w s k m l

theorem lift {p : Model} {a : Offer} {r : Client.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Client.Fits p a r s k m l) : Fits p a ⟨r,0⟩ s k m l := by
  have eq : (Prices.mk r 0).rule p m = r.rule p m := by
    simp [Prices.rule,Prices.strong,Client.Prices.rule]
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
end Erdos151.PriceCheck.Paired.Live.Link
