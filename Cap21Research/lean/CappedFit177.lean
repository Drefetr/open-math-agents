import PairFit178

/-! Independent suffix prices. The root energy term still uses the two
    counters. Each threshold instead charges the clipped loss at every
    late deletion and takes the entire base on the target side. -/
namespace Erdos151.Cap21.Capped
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds Slice)
open Erdos151.Cap21.Paired (Direction)

def clipped (e : ℤ) : ℤ := (min 8 e.toNat : ℕ)

def cappedRow (j : Slice) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  if pre && decide (j.r ≤ 3*e+2*B-26) then j.value m 8 (8+(x.a:ℤ)) 0
  else
    let c := max 0 (min x.excess ((j.r-1+2*(13-(x.h:ℤ)))/3))
    let w := min (max 0 ((3*x.excess+2*(x.b:ℤ)-26-j.r+3)/3)) (max 0 x.excess)
    j.value m c (x.excess-w) (if pre then clipped e else 0)

def selected (b : Bid) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  b.host 0 x - b.inactive*(2*(x.h:ℤ)+x.r) - (b.paid:ℤ)*(16+2*e+4*B) -
    (if pre then (b.energy:ℤ)*(2*e) else 0) +
    (b.cuts.map fun j => cappedRow j m x pre e B).sum +
    (b.crossing:ℤ)*(2*B-x.b-x.h)

def budget (b : Bid) (s k : ℕ) (m : ℤ) : ℤ :=
  (b.f:ℤ)*(3*base179 k) + (b.root:ℤ)*base179 k +
    (b.energy:ℤ)*(base179 k-discount179 s k) + (b.reserve:ℤ)*19 +
    (b.cuts.map fun j => j.value m (base179 k) (base179 k) 0).sum

def total (l : Bounds) (s k : ℕ) : ℤ :=
  ((s-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last + ((177-s:ℕ):ℤ)*l.idle +
    2*((177-s:ℕ):ℤ)*l.d0 + 2*((s-(k+1):ℕ):ℤ)*l.d1

/-- The host columns were checked at order 179. Each active comparison
    increases by eight when moving to 177. -/
def target (b : Bid) (s k : ℕ) (m : ℤ) : ℤ := budget b s k m - 8*(s:ℤ)*b.f

structure Fits (a : Direction) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  funded : a.funded
  off : ∀ x, ValidRow x → x.live = false → a.b.off s x ≤ l.idle
  stay : ∀ x, ValidRow x → x.live = true → a.b.surv m x + a.cost x ≤ l.stay
  pre : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 3*e+2*B-26 → selected a.b m x true e B - a.fee x ≤ l.pre
  last : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → 3*e+2*B-26 ≤ m → selected a.b m x false e B - a.fee x ≤ l.last
  idle : ∀ d : ℕ, d ≤ 21 → a.b.line (k+2) false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ x.width →
    a.b.line (k+2) true i + a.b.line (k+2) true j ≤
      2*l.d1 + a.cost x + (a.penalty:ℤ)*bareGap x ((i:ℤ)+j)
  strict : total l s k < target a.b s k m

def Covered : Prop := ∀ s k : ℕ, 20+k ≤ s → s ≤ 177 → ∀ m : ℤ, -23 ≤ m → m ≤ 13 →
    ∃ a l, Fits a s k m l

end Erdos151.Cap21.Capped
