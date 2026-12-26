import PriceGenerator
import Terminal162
import Host162

/-! Finite arithmetic interface. Each bid combines three signed identities
with nonnegative prices for the host, terminal and trajectory bounds. -/
namespace Erdos151.Cap20
open Erdos151.GeneralLower.PaidDeletion.DirectBand

open Erdos151.Cap19 (Slice Bounds)
open Erdos151.PriceCheck

/-- The additional nonnegative price pays for the bare edges between
    deleted vertices and the active survivors. -/
structure Bid extends Erdos151.Cap19.Bid where
  crossing : ℕ

def ValidRow (x : CutRow) : Prop :=
  x.m ≠ 1 ∧ x.d ≤ 20 ∧ x.a ≤ x.b ∧ x.q ≤ x.m ∧ (x.live = true → 8 ≤ x.q)

def base162 (k : ℕ) : ℤ := 16+8*(k:ℤ)

def discount162 (s k : ℕ) : ℤ :=
  let gap := s-20-k
  12*((gap/11:ℕ):ℤ)+4*((gap/19:ℕ):ℤ)

def row20 (j : Slice) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  if pre && decide (j.r ≤ 3*e+2*B-24) then j.value m 8 (8+(x.a:ℤ)) 0
  else
    let c := max 0 (min x.excess ((j.r-1+2*(12-(x.h:ℤ)))/3))
    let w := min (max 0 ((3*x.excess+2*(x.b:ℤ)-24-j.r+3)/3)) (max 0 x.excess)
    j.value m c (x.excess-w) (if pre then 2*e else 0)

def hostBase (b : Erdos151.Cap19.Bid) (s : ℕ) (x : CutRow) : ℤ :=
  b.u*x.bareFlow + b.v*x.markFlow + (b.paid:ℤ)*x.width +
    b.inactive*(if x.live then 0 else x.width) +
    (b.f:ℤ)*x.activeAt bill20 162 + (b.g:ℤ)*x.inactiveAt bill20 s +
    (b.h:ℤ)*x.hitAt bill20 20 s + ((b.root:ℤ)+b.energy)*x.excess

def model162 : Model where
  C := 20
  n := 162
  q := 20
  beta := 16
  host := hostBase
  child := fun m => (flo19 m : ℤ)

def Bid.host (b : Bid) := hostBase b.toBid

def Bid.off (b : Bid) (s : ℕ) (x : CutRow) := b.host s x

def Bid.surv (b : Bid) (m : ℤ) (x : CutRow) : ℤ :=
  b.host 0 x + (if 2*(x.h:ℤ) ≤ m+24 then (b.reserve:ℤ) else 0) +
    (b.cuts.map fun j => row20 j m x false 0 0).sum

def Bid.selected (b : Bid) (m : ℤ) (x : CutRow) (pre : Bool) (e B : ℤ) : ℤ :=
  b.host 0 x - b.inactive*(2*(x.h:ℤ)+x.r) - (b.paid:ℤ)*(16+2*e+4*B) -
    (if pre then (b.energy:ℤ)*(2*e) else 0) +
    (b.cuts.map fun j => row20 j m x pre e B).sum +
    (b.crossing:ℤ)*(2*B-x.b-x.h)

def Bid.line (b : Bid) (k : ℕ) (tag : Bool) (d : ℕ) : ℤ :=
  (b.z:ℤ)*Z k d - (b.paid:ℤ)*d - (if tag then 0 else b.inactive*(d:ℤ))

def Bid.target (b : Bid) (s k : ℕ) (m : ℤ) : ℤ :=
  (b.f:ℤ)*(3*base162 k) + (b.root:ℤ)*base162 k +
    (b.energy:ℤ)*(base162 k-discount162 s k) + (b.reserve:ℤ)*19 +
    (b.cuts.map fun j => j.value m (base162 k) (base162 k) (discount162 s k)).sum

def total162 (l : Bounds) (s k : ℕ) : ℤ :=
  ((s-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last + ((162-s:ℕ):ℤ)*l.idle +
    2*((162-s:ℕ):ℤ)*l.d0 + 2*((s-(k+1):ℕ):ℤ)*l.d1

def Bid.fits (b : Bid) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop :=
  (∀ x, ValidRow x → x.live = false → b.off s x ≤ l.idle) ∧
  (∀ x, ValidRow x → x.live = true → b.surv m x ≤ l.stay) ∧
  (∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 3*e+2*B-24 → b.selected m x true e B ≤ l.pre) ∧
  (∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → 3*e+2*B-24 ≤ m → b.selected m x false e B ≤ l.last) ∧
  (∀ d : ℕ, d ≤ 20 → b.line k false d ≤ l.d0) ∧
  (∀ d : ℕ, d ≤ 20 → b.line k true d ≤ l.d1) ∧
  total162 l s k < b.target s k m

def Covered : Prop :=
  ∀ s k : ℕ, 20+k ≤ s → s ≤ 162 → ∀ m : ℤ, -21 ≤ m → m ≤ 12 →
    ∃ b : Bid, ∃ l, b.fits s k m l

end Erdos151.Cap20
