import Terminal147
import Host147

/-! Finite arithmetic interface. Each bid combines three signed identities
with nonnegative prices for the host, terminal and trajectory bounds. -/
namespace Erdos151.Cap19
open Erdos151.GeneralLower.PaidDeletion.DirectBand

structure Slice where
  r : ℤ
  c : ℕ
  t : ℕ
  cs : ℕ
  ts : ℕ

structure Bid where
  u : ℤ
  v : ℤ
  inactive : ℤ
  z : ℕ
  paid : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  root : ℕ
  energy : ℕ
  reserve : ℕ
  cuts : List Slice

structure Bounds where
  stay : ℤ
  pre : ℤ
  last : ℤ
  idle : ℤ
  d0 : ℤ
  d1 : ℤ

def ValidRow (x : CutRow) : Prop :=
  x.m ≠ 1 ∧ x.d ≤ 19 ∧ x.a ≤ x.b ∧ x.q ≤ x.m ∧ (x.live = true → 8 ≤ x.q)

def base147 (k : ℕ) : ℤ := 16+8*(k:ℤ)

def discount147 (s k : ℕ) : ℤ :=
  let gap := s-20-k
  11*((gap/11:ℕ):ℤ)+3*((gap/19:ℕ):ℤ)

def Slice.value (j : Slice) (m c t e : ℤ) : ℤ :=
  if m < j.r then (j.c:ℤ)*c + (j.t:ℤ)*t + (j.cs:ℤ)*(c-e) + (j.ts:ℤ)*(t-e)
  else 0

def Slice.row (j : Slice) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  if pre && decide (j.r ≤ 3*e+2*B-22) then j.value m 8 (8+(x.a:ℤ)) 0
  else
    let c := max 0 (min x.excess ((j.r-1+2*(11-(x.h:ℤ)))/3))
    let w := min (max 0 ((3*x.excess+2*(x.b:ℤ)-22-j.r+3)/3)) (max 0 x.excess)
    j.value m c (x.excess-w) (if pre then 2*e else 0)

def Bid.host (b : Bid) (s : ℕ) (x : CutRow) : ℤ :=
  b.u*x.bareFlow + b.v*x.markFlow + (b.paid:ℤ)*x.width +
    b.inactive*(if x.live then 0 else x.width) +
    (b.f:ℤ)*x.activeAt bill19 147 + (b.g:ℤ)*x.inactiveAt bill19 s +
    (b.h:ℤ)*x.hitAt bill19 19 s + ((b.root:ℤ)+b.energy)*x.excess

def Bid.off (b : Bid) (s : ℕ) (x : CutRow) := b.host s x

def Bid.surv (b : Bid) (m : ℤ) (x : CutRow) : ℤ :=
  b.host 0 x + (if 2*(x.h:ℤ) ≤ m+22 then (b.reserve:ℤ) else 0) +
    (b.cuts.map fun j => j.row m x false 0 0).sum

def Bid.selected (b : Bid) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  b.host 0 x - b.inactive*(2*(x.h:ℤ)+x.r) - (b.paid:ℤ)*(16+2*e+4*B) -
    (if pre then (b.energy:ℤ)*(2*e) else 0) +
    (b.cuts.map fun j => j.row m x pre e B).sum

def Bid.line (b : Bid) (k : ℕ) (tag : Bool) (d : ℕ) : ℤ :=
  (b.z:ℤ)*Z k d - (b.paid:ℤ)*d - (if tag then 0 else b.inactive*(d:ℤ))

def Bid.target (b : Bid) (s k : ℕ) (m : ℤ) : ℤ :=
  (b.f:ℤ)*(3*base147 k) + (b.root:ℤ)*base147 k +
    (b.energy:ℤ)*(base147 k-discount147 s k) + (b.reserve:ℤ)*19 +
    (b.cuts.map fun j => j.value m (base147 k) (base147 k) (discount147 s k)).sum

def Bounds.total (l : Bounds) (s k : ℕ) : ℤ :=
  ((s-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last + ((147-s:ℕ):ℤ)*l.idle +
    2*((147-s:ℕ):ℤ)*l.d0 + 2*((s-(k+1):ℕ):ℤ)*l.d1

def Bid.fits (b : Bid) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop :=
  (∀ x, ValidRow x → x.live = false → b.off s x ≤ l.idle) ∧
  (∀ x, ValidRow x → x.live = true → b.surv m x ≤ l.stay) ∧
  (∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 3*e+2*B-22 → b.selected m x true e B ≤ l.pre) ∧
  (∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → 3*e+2*B-22 ≤ m → b.selected m x false e B ≤ l.last) ∧
  (∀ d : ℕ, d ≤ 19 → b.line k false d ≤ l.d0) ∧
  (∀ d : ℕ, d ≤ 19 → b.line k true d ≤ l.d1) ∧
  l.total s k < b.target s k m

def Covered : Prop :=
  ∀ s k : ℕ, 20+k ≤ s → s ≤ 147 → ∀ m : ℤ, -19 ≤ m → m ≤ 11 →
    ∃ b : Bid, ∃ l, b.fits s k m l

end Erdos151.Cap19
