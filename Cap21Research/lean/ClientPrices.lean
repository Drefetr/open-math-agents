import IntrinsicPrices

/-! The client, link and incidence prices use the same rule for counting
    tens, survivors, last excess, all excess and contacts to eights. -/
namespace Erdos151.PriceCheck.Paired.Live
open Erdos151.Cap19 (Bounds)

structure TenCut where
  tens : ℤ
  count : ℤ
  excess : ℤ
  target : ℤ
  energy : ℤ := 0
  contacts : ℤ := 1

def TenCut.row (c : TenCut) (u : Label) : ℤ :=
  c.tens*(if u.extra = 2 then u.onSet else 0) + c.count*u.onSet + c.energy*u.extra -
    c.contacts*(if u.extra = 0 then u.link else 0)

def TenCut.last (c : TenCut) (e : ℤ) : ℤ :=
  c.tens*(if e = 2 then 1 else 0) + c.energy*e + c.excess*e

def TenCut.extend (c : TenCut) (r : Rule) (v : ℕ) : Rule where
  gain u := r.gain u + (v:ℤ)*c.row u
  final e := r.final e + (v:ℤ)*c.last e
  bonus p := r.bonus p + (v:ℤ)*c.target

theorem TenCut.reward_add (c : TenCut) (r : Rule) (v : ℕ) (a : Offer) (x d u) :
    (c.extend r v).reward a x d u = r.reward a x d u + (v:ℤ)*c.row u := by
  unfold Rule.reward TenCut.extend
  dsimp only
  ring

@[simp] theorem TenCut.zero (c : TenCut) (r : Rule) : c.extend r 0 = r := by
  simp [TenCut.extend]

namespace Client

/-- T₁₀ + 2V + 3Z - J₈ ≥ 41 where V counts survivors. -/
def cut : TenCut := { tens := 1, count := 2, excess := 3, target := 41 }
def weight := cut.row
def lastWeight := cut.last

structure Prices where
  base : Sharp.Prices
  clients : ℕ

def Prices.strong (w : Prices) : Rule := cut.extend w.base.strong w.clients

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : Rule :=
  if m + 2*p.width ≤ 6 then w.strong else w.base.base.rule

theorem reward_eq (a : Offer) (w : Prices) (x d u) :
    w.strong.reward a x d u = w.base.strong.reward a x d u + (w.clients:ℤ)*weight u :=
  cut.reward_add w.base.strong w.clients a x d u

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
end Client
end Erdos151.PriceCheck.Paired.Live
