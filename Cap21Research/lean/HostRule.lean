import LiveModel

/-! A survivor reward may depend on its original host and attached
    degrees. A deletion reward can be paid on both early and last rows. -/
namespace Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)

structure HostRule where
  reward : Offer → CutRow → ℤ → Label → ℤ
  final : ℤ → ℤ
  overflow : ℤ → ℤ
  bonus : Model → ℤ

def HostRule.deletion (w : HostRule) (pre : Bool) (e : ℤ) :=
  (if pre then 0 else w.final e) + w.overflow e

def Rule.hostRule (r : Rule) : HostRule := ⟨r.reward, r.final, fun _ => 0, r.bonus⟩

structure HostPriced (p : Model) (a : Offer) (w : HostRule) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  off : ∀ x, p.valid x → x.live = false → p.host a.b s x ≤ l.idle
  stay : ∀ x, p.valid x → x.live = true → p.stay a.b m x + a.cost x ≤ l.stay
  pre : ∀ x, p.valid x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ p.height e B → pick p a m x true e B + w.deletion true e ≤ l.pre
  last : ∀ x, p.valid x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → p.height e B ≤ m →
    pick p a m x false e B + w.deletion false e ≤ l.last
  idle : ∀ d : ℕ, d ≤ p.C → p.line a.b k false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ p.C → j ≤ p.C → (i:ℤ)+j ≤ x.width →
    ∀ u, Valid (m+2*p.width) x ((i:ℤ)+j) u →
    p.line a.b k true i + p.line a.b k true j + w.reward a x ((i:ℤ)+j) u ≤
      2*l.d1 + a.cost x
  strict : p.total l s k < p.target a.b s k m + w.bonus p

theorem Priced.host {p : Model} {a : Offer} {r : Rule} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Priced p a r s k m l) : HostPriced p a r.hostRule s k m l := by
  refine ⟨h.off,h.stay,?_,?_,h.idle,h.pair,h.strict⟩
  · simpa [Rule.hostRule,HostRule.deletion] using h.pre
  · simpa [Rule.hostRule,HostRule.deletion] using h.last

#print axioms Priced.host
end Erdos151.PriceCheck.Paired.Live
