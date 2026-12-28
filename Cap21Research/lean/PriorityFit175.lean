import ReachFit176

/-! Price the peak 2e+B. At a threshold r above the peak, the late
    vertices have excess at most (r−1−B)/2. Keep the two bounds
    using the remaining bare degree and the original bare degree. -/
namespace Erdos151.Cap21.Priority
open Reach (Direction width gap price adjust cost supply links off budget drop)
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds Slice)

def slice (j : Slice) (m : ℤ) (x : CutRow) (pre bad : Bool) (e B : ℤ) : ℤ :=
  if pre && decide (j.r ≤ 2*e+B) then j.value m 8 (8+(x.a:ℤ)) 0
  else
    let c := max 0 (min x.excess ((j.r-1-B)/2))
    let t := max 0 (min x.excess ((j.r-1-x.b)/2))
    j.value m c t (if pre then drop bad e else 0)

def stay (a : Direction) (m : ℤ) (x : CutRow) (B : ℤ) :=
  a.b.host 0 x + (a.rate:ℤ)*supply x - a.cross*((x.b:ℤ)-B) +
    (if B ≤ m then (a.b.reserve:ℤ) + a.rate*(links x:ℤ) else 0) +
    (a.b.cuts.map fun j => slice j m x false false 0 B).sum

def selected (a : Direction) (m : ℤ) (x : CutRow) (pre bad : Bool) (e B : ℤ) : ℤ :=
  let b := a.b
  b.host 0 x + (a.rate:ℤ)*supply x - b.inactive*(2*(x.h:ℤ)+x.r) - (b.paid:ℤ)*(16+2*e+4*B) -
    (if pre then (b.energy:ℤ)*(2*e) else 0) +
    (b.cuts.map fun j => slice j m x pre bad e B).sum +
    a.cross*(2*B-x.b-x.h) +
    (if pre then (if bad then -(a.counter:ℤ) else 0) else (a.rate:ℤ)*links x)

def total (l : Bounds) (s k : ℕ) : ℤ :=
  ((s-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last + ((175-s:ℕ):ℤ)*l.idle +
    2*((175-s:ℕ):ℤ)*l.d0 + 2*((s-(k+1):ℕ):ℤ)*l.d1

def target (a : Direction) (s k : ℕ) (m : ℤ) : ℤ :=
  budget a.b s k m - 16*(s:ℤ)*a.b.f + (a.rate:ℤ)*(40*(175-s:ℕ)) -
    (a.counter:ℤ)*((s-20-k)/11:ℕ)

structure Fits (a : Direction) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  funded : a.penalty ≤ 2*a.b.paid
  off : ∀ x, ValidRow x → x.live = false → off a s x ≤ l.idle
  stay : ∀ x, ValidRow x → x.live = true → ∀ B : ℤ, (x.h:ℤ) ≤ B → B ≤ x.b → stay a m x B + cost a x B ≤ l.stay
  pre : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 2*e+B → ∀ bad, selected a m x true bad e B - a.toDirection.fee x ≤ l.pre
  last : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → 2*e+B ≤ m → selected a m x false false e B - a.toDirection.fee x ≤ l.last
  idle : ∀ d : ℕ, d ≤ 21 → a.b.line (k+4) false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ B : ℤ, ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ width x B →
    a.b.line (k+4) true i + a.b.line (k+4) true j ≤
      2*l.d1 + cost a x B + (a.penalty:ℤ)*gap x B ((i:ℤ)+j)
  strict : total l s k < target a s k m

def Covered : Prop := ∀ s k : ℕ, 20+k ≤ s → s ≤ 175 → ∀ m : ℤ, 2 ≤ m → m ≤ 26 →
    ∃ a l, Fits a s k m l

end Erdos151.Cap21.Priority
