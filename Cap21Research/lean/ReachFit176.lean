import TwentyReach
import ReachEnergy

/-! The same price on each suffix, with one shared charge for large
losses. Index the paired upper lines by the actual surviving bare degree. -/
namespace Erdos151.Cap21.Reach
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds Slice)
open Erdos151.Cap21.Paired (Line validLine)

structure Direction extends Paired.Direction where
  cross : ℤ
  rate : ℕ
  counter : ℕ

def width (x : CutRow) (B : ℤ) := x.width-2*((x.b:ℤ)-B)

def gap (x : CutRow) (B t : ℤ) := max 0 (7+(x.r:ℤ)+2*B-t)

def price (l : Line) (x : CutRow) (B : ℤ) : ℤ :=
  2*l.intercept + l.slope*(if l.slope < 0 then width x B-x.excess-1 else width x B)

def adjust (h : Line) : List Line → CutRow → ℤ → ℤ
  | [], x, B => price h x B
  | l::ls, x, B => min (price l x B) (adjust h ls x B)

def cost (a : Direction) := adjust a.head a.more

theorem lineBound {b : Bid} {p k : ℕ} {u : ℤ} {l : Line} (h : validLine b p k u l)
    {x : CutRow} (on : x.live = true) {B : ℤ} {i j : ℕ} (di : i ≤ 21) (dj : j ≤ 21)
    (w : (i:ℤ)+j ≤ width x B) :
    b.line (k+1) true i + b.line (k+1) true j ≤
      2*u + price l x B + (p:ℤ)*gap x B ((i:ℤ)+j) := by
  have hi := h.2 i di
  have hj := h.2 j dj
  have nn : 0 ≤ gap x B ((i:ℤ)+j) := le_max_left _ _
  have fee := mul_nonneg (Int.natCast_nonneg p) nn
  unfold price
  split
  · rename_i neg
    have short : width x B-x.excess-1-((i:ℤ)+j) ≤ gap x B ((i:ℤ)+j) := by
      simp only [gap,width,CutRow.width,CutRow.d,CutRow.r,CutRow.excess,on,if_true]
      omega
    have a := mul_le_mul_of_nonneg_left short (neg_nonneg.mpr neg.le)
    have bnd := mul_le_mul_of_nonneg_right (neg_le.mp h.1) nn
    linarith only [a,bnd,hi,hj]
  · rename_i pos
    have a := mul_le_mul_of_nonneg_left w (le_of_not_gt pos)
    linarith only [hi,hj,a,fee]

def slice (j : Slice) (m : ℤ) (x : CutRow) (pre bad : Bool) (e B : ℤ) : ℤ :=
  if pre && decide (j.r ≤ 3*e+2*B-26) then j.value m 8 (8+(x.a:ℤ)) 0
  else
    let c := max 0 (min x.excess ((j.r-1+2*(13-B))/3))
    let w := min (max 0 ((3*x.excess+2*(x.b:ℤ)-26-j.r+3)/3)) (max 0 x.excess)
    j.value m c (x.excess-w) (if pre then drop bad e else 0)

def off (a : Direction) (s : ℕ) (x : CutRow) :=
  a.b.off s x + (a.rate:ℤ)*supply x

def stay (a : Direction) (m : ℤ) (x : CutRow) (B : ℤ) :=
  a.b.host 0 x + (a.rate:ℤ)*supply x - a.cross*((x.b:ℤ)-B) +
    (if 2*B ≤ m+26 then (a.b.reserve:ℤ) + a.rate*(links x:ℤ) else 0) +
    (a.b.cuts.map fun j => slice j m x false false 0 B).sum

def selected (a : Direction) (m : ℤ) (x : CutRow) (pre bad : Bool) (e B : ℤ) : ℤ :=
  let b := a.b
  b.host 0 x + (a.rate:ℤ)*supply x - b.inactive*(2*(x.h:ℤ)+x.r) - (b.paid:ℤ)*(16+2*e+4*B) -
    (if pre then (b.energy:ℤ)*(2*e) else 0) +
    (b.cuts.map fun j => slice j m x pre bad e B).sum +
    a.cross*(2*B-x.b-x.h) +
    (if pre then (if bad then -(a.counter:ℤ) else 0) else (a.rate:ℤ)*links x)

def budget (b : Bid) (s k : ℕ) (m : ℤ) : ℤ :=
  (b.f:ℤ)*(3*base179 k) + (b.root:ℤ)*base179 k +
    (b.energy:ℤ)*(base179 k-discount179 s k) + (b.reserve:ℤ)*19 +
    (b.cuts.map fun j => j.value m (base179 k) (base179 k) 0).sum

def total (l : Bounds) (s k : ℕ) : ℤ :=
  ((s-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last + ((176-s:ℕ):ℤ)*l.idle +
    2*((176-s:ℕ):ℤ)*l.d0 + 2*((s-(k+1):ℕ):ℤ)*l.d1

def target (a : Direction) (s k : ℕ) (m : ℤ) : ℤ :=
  budget a.b s k m - 12*(s:ℤ)*a.b.f + (a.rate:ℤ)*(40*(176-s:ℕ)) -
    (a.counter:ℤ)*((s-20-k)/11:ℕ)

structure Fits (a : Direction) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  funded : a.penalty ≤ 2*a.b.paid
  off : ∀ x, ValidRow x → x.live = false → off a s x ≤ l.idle
  stay : ∀ x, ValidRow x → x.live = true → ∀ B : ℤ, (x.h:ℤ) ≤ B → B ≤ x.b → stay a m x B + cost a x B ≤ l.stay
  pre : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 3*e+2*B-26 → ∀ bad, selected a m x true bad e B - a.toDirection.fee x ≤ l.pre
  last : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → 3*e+2*B-26 ≤ m → selected a m x false false e B - a.toDirection.fee x ≤ l.last
  idle : ∀ d : ℕ, d ≤ 21 → a.b.line (k+3) false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ B : ℤ, ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ width x B →
    a.b.line (k+3) true i + a.b.line (k+3) true j ≤
      2*l.d1 + cost a x B + (a.penalty:ℤ)*gap x B ((i:ℤ)+j)
  strict : total l s k < target a s k m

def Covered : Prop := ∀ s k : ℕ, 20+k ≤ s → s ≤ 176 → ∀ m : ℤ, -23 ≤ m → m ≤ 13 →
    ∃ a l, Fits a s k m l

end Erdos151.Cap21.Reach
