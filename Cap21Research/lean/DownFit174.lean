import PriorityColumns175

/-! For small supports, price the shortfall of each active vertex
separately. The last removal attains the peak. -/
namespace Erdos151.Cap21.Down
open Reach (width gap cost off budget links)
open Priority (stay selected)
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds)

def holes (d : ℕ) := min 30 ((3+(21-d)).choose 3 - 1)

def supply (x : CutRow) := x.r*x.q + if x.live then 0 else 2*holes x.d

def gain (x : CutRow) : ℤ :=
  (supply x : ℤ) - if x.live then ((288 - links x : ℕ) : ℤ) else 0

structure Offer where
  dir : Reach.Direction
  localRate : ℕ

def bonus (a : Offer) (x : CutRow) := (a.localRate : ℤ) * gain x

def total (l : Bounds) (s k : ℕ) : ℤ :=
  ((s-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last + ((174-s:ℕ):ℤ)*l.idle +
    2*((174-s:ℕ):ℤ)*l.d0 + 2*((s-(k+1):ℕ):ℤ)*l.d1

def target (a : Offer) (s k : ℕ) (m : ℤ) : ℤ :=
  budget a.dir.b s k m - 20*(s:ℤ)*a.dir.b.f + (a.dir.rate:ℤ)*(40*(174-s:ℕ)) -
    (a.dir.counter:ℤ)*((s-20-k)/11:ℕ) - (a.localRate:ℤ)*(348*((s-30:ℕ):ℤ))

structure Fits (a : Offer) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  funded : a.dir.penalty ≤ 2*a.dir.b.paid
  off : ∀ x, ValidRow x → x.live = false → off a.dir s x + bonus a x ≤ l.idle
  stay : ∀ x, ValidRow x → x.live = true → ∀ B : ℤ, (x.h:ℤ) ≤ B → B ≤ x.b → stay a.dir m x B + bonus a x + cost a.dir x B ≤ l.stay
  pre : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 2*e+B → ∀ bad, selected a.dir m x true bad e B + bonus a x - a.dir.toDirection.fee x ≤ l.pre
  last : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → 2*e+B = m → selected a.dir m x false false e B + bonus a x - a.dir.toDirection.fee x ≤ l.last
  idle : ∀ d : ℕ, d ≤ 21 → a.dir.b.line (k+5) false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ B : ℤ, ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ width x B →
    a.dir.b.line (k+5) true i + a.dir.b.line (k+5) true j ≤
      2*l.d1 + cost a.dir x B + (a.dir.penalty:ℤ)*gap x B ((i:ℤ)+j)
  strict : total l s k < target a s k m

def Covered : Prop := ∀ s k : ℕ, 20+k ≤ s → s ≤ 174 → ∀ m : ℤ, 2 ≤ m → m ≤ 26 →
    ∃ a l, Fits a s k m l

end Erdos151.Cap21.Down
