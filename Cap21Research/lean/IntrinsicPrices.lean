import LiveGenerator

/-! Two additional prices at translated peaks at most six. Neither
    inequality tests the size of the live set when evaluating a row. -/
namespace Erdos151.PriceCheck.Paired.Live.Sharp
open Erdos151.Cap19 (Bounds)

def tenLink (l : Label) : ℤ := if l.extra = 2 then l.link else 0

/-- D copies of the last vertex are included in the total live count.
    V and E count survivors only. Z is the excess at the last vertex. -/
def Cuts (D V E Z J : ℤ) : Prop :=
  60*D ≤ 2*(E+Z) + (V+D) ∧ 23*D ≤ J + V + 4*Z

instance (D V E Z J : ℤ) : Decidable (Cuts D V E Z J) := by
  unfold Cuts; infer_instance

structure Prices where
  base : Rates
  density : ℕ
  tens : ℕ

def Prices.added (w : Prices) (u : Label) : ℤ :=
  (w.density:ℤ)*(2*u.extra + u.onSet) + (w.tens:ℤ)*(tenLink u + u.onSet)

def Prices.last (w : Prices) := 2*(w.density:ℤ) + 4*(w.tens:ℤ)

def Prices.target (w : Prices) := 59*(w.density:ℤ) + 23*(w.tens:ℤ)

def Prices.strong (w : Prices) : Rule where
  gain := fun u => w.base.rule.gain u + w.added u
  final := fun e => w.base.final e + w.last*e
  bonus := fun p => w.base.bonus p + w.target

def Prices.rule (w : Prices) (p : Model) (m : ℤ) : Rule :=
  if m + 2*p.width ≤ 6 then w.strong else w.base.rule

theorem extra_payment {D V E Z J : ℤ} (h : Cuts D V E Z J) (w : Prices) :
    D*w.target ≤ (w.density:ℤ)*(2*E+V) + (w.tens:ℤ)*(J+V) + w.last*Z := by
  unfold Prices.target Prices.last
  linarith only [mul_le_mul_of_nonneg_left h.1 (Int.natCast_nonneg w.density),
    mul_le_mul_of_nonneg_left h.2 (Int.natCast_nonneg w.tens)]

theorem reward_eq (a : Offer) (w : Prices) (x d u) :
    w.strong.reward a x d u = reward a w.base x d u + w.added u := by
  unfold Rule.reward Prices.strong Rates.rule reward
  dsimp only
  ring

abbrev Fits (p : Model) (a : Offer) (w : Prices) (s k : ℕ) (m : ℤ) (l : Bounds) :=
  Priced p a (w.rule p m) s k m l

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a w l, Fits p a w s k m l

theorem lift {p : Model} {a : Offer} {r : Rates} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Live.Fits p a r s k m l) : Fits p a ⟨r,0,0⟩ s k m l := by
  have eq : (Prices.mk r 0 0).rule p m = r.rule := by
    simp [Prices.rule,Prices.strong,Prices.target,Prices.last,Prices.added,Rates.rule]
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

#print axioms extra_payment
#print axioms lift
#print axioms sound
end Erdos151.PriceCheck.Paired.Live.Sharp
