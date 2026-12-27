import PriceGenerator
import SevenTrial

/-! The paired arithmetic criterion for a general price model. The host
    and the comparison floor are evaluated at the model's own order.
    A row cost is arbitrary. Affine majorants provide one way to produce it. -/
namespace Erdos151.PriceCheck.Paired
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds Bid)

/-- Use the supplied repair bill at the actual cap and order. -/
def model (C n q : ℕ) (beta : ℤ) (bill : ℕ → ℕ → ℕ) (child : ℕ → ℤ) : Model where
  C := C
  n := n
  q := q
  beta := beta
  child := child
  host := fun b s x =>
    b.u*x.bareFlow + b.v*x.markFlow + (b.paid:ℤ)*x.width +
    b.inactive*(if x.live then 0 else x.width) +
    (b.f:ℤ)*x.activeAt bill n + (b.g:ℤ)*x.inactiveAt bill s +
    (b.h:ℤ)*x.hitAt bill C s + ((b.root:ℤ)+b.energy)*x.excess

structure Offer where
  b : Bid
  crossing : ℕ
  penalty : ℕ
  cost : CutRow → ℤ

def Offer.funded (a : Offer) : Prop :=
  a.penalty ≤ 2*a.b.paid ∧ 2*a.penalty ≤ a.crossing

instance (a : Offer) : Decidable a.funded := by unfold Offer.funded; infer_instance

def Offer.fee (a : Offer) (x : CutRow) : ℤ := 2*(a.b.paid:ℤ)*x.r

def pick (p : Model) (a : Offer) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  p.pick a.b m x pre e B + (a.crossing:ℤ)*(2*B-x.b-x.h) - a.fee x

structure Fits (p : Model) (a : Offer) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  funded : a.funded
  off : ∀ x, p.valid x → x.live = false → p.host a.b s x ≤ l.idle
  stay : ∀ x, p.valid x → x.live = true → p.stay a.b m x + a.cost x ≤ l.stay
  pre : ∀ x, p.valid x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ p.height e B → pick p a m x true e B ≤ l.pre
  last : ∀ x, p.valid x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → p.height e B ≤ m → pick p a m x false e B ≤ l.last
  idle : ∀ d : ℕ, d ≤ p.C → p.line a.b k false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ p.C → j ≤ p.C → (i:ℤ)+j ≤ x.width →
    p.line a.b k true i + p.line a.b k true j ≤
      2*l.d1 + a.cost x + (a.penalty:ℤ)*bareGap x ((i:ℤ)+j)
  strict : p.total l s k < p.target a.b s k m

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → ∃ a l, Fits p a s k m l

/-- Payment P includes marks to originally inactive vertices, R.
    Only P − 2R is available for the deficit F. This inequality works
    for both graph counts and weighted arithmetic profiles. -/
theorem fund {a : Offer} (h : a.funded) {P R X F : ℤ} (nn : 0 ≤ P-2*R)
    (cross : 0 ≤ X) (gap : 2*F ≤ P-2*R+4*X) :
    (a.penalty:ℤ)*F + 2*(a.b.paid:ℤ)*R ≤ (a.b.paid:ℤ)*P + (a.crossing:ℤ)*X := by
  have pay := mul_le_mul_of_nonneg_right
    (show (a.penalty:ℤ) ≤ 2*a.b.paid by exact_mod_cast h.1) nn
  have price := mul_le_mul_of_nonneg_right
    (show 2*(a.penalty:ℤ) ≤ a.crossing by exact_mod_cast h.2) cross
  have hit := mul_le_mul_of_nonneg_left gap (Int.natCast_nonneg a.penalty)
  linarith only [hit,pay,price]

#print axioms fund
end Erdos151.PriceCheck.Paired
