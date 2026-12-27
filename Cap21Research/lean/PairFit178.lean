import Sheet179
import SevenTrial

/-! A paired certificate for any support, deletion count and peak.
    The two degrees of an inactive vertex are tested separately.
    The marked slack and the bare crossing fund the tagged deficit. -/
namespace Erdos151.Cap21.Paired
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds)

structure Line where
  slope : ℤ
  intercept : ℤ

def Line.cost (l : Line) (x : CutRow) : ℤ :=
  2*l.intercept + l.slope*(if l.slope < 0 then x.width-x.excess-1 else x.width)

def adjust (h : Line) : List Line → CutRow → ℤ
  | [], x => h.cost x
  | l::ls, x => min (l.cost x) (adjust h ls x)

structure Direction where
  b : Bid
  penalty : ℕ
  head : Line
  more : List Line

def Direction.cost (a : Direction) := adjust a.head a.more

def Direction.fee (a : Direction) (x : CutRow) : ℤ := 2*(a.b.paid:ℤ)*x.r

def Direction.funded (a : Direction) : Prop :=
  a.penalty ≤ 2*a.b.paid ∧ 2*a.penalty ≤ a.b.crossing

instance (a : Direction) : Decidable a.funded := by unfold Direction.funded; infer_instance

def validLine (b : Bid) (p k : ℕ) (u : ℤ) (l : Line) : Prop :=
  -(p:ℤ) ≤ l.slope ∧ ∀ d : ℕ, d ≤ 21 →
    b.line (k+1) true d ≤ u + l.intercept + l.slope*d

theorem lineBound {b : Bid} {p k : ℕ} {u : ℤ} {l : Line} (h : validLine b p k u l)
    {x : CutRow} (on : x.live = true) {i j : ℕ} (di : i ≤ 21) (dj : j ≤ 21)
    (w : (i:ℤ)+j ≤ x.width) :
    b.line (k+1) true i + b.line (k+1) true j ≤
      2*u + l.cost x + (p:ℤ)*bareGap x ((i:ℤ)+j) := by
  have hi := h.2 i di
  have hj := h.2 j dj
  have nn : 0 ≤ bareGap x ((i:ℤ)+j) := le_max_left _ _
  have fee := mul_nonneg (Int.natCast_nonneg p) nn
  unfold Line.cost
  split
  · rename_i neg
    have short : x.width-x.excess-1-((i:ℤ)+j) ≤ bareGap x ((i:ℤ)+j) := by
      simp only [bareGap,CutRow.width,CutRow.d,CutRow.r,CutRow.excess,on,if_true]
      omega
    have a := mul_le_mul_of_nonneg_left short (neg_nonneg.mpr neg.le)
    have bnd := mul_le_mul_of_nonneg_right (neg_le.mp h.1) nn
    linarith only [a,bnd,hi,hj]
  · rename_i pos
    have a := mul_le_mul_of_nonneg_left w (le_of_not_gt pos)
    linarith only [hi,hj,a,fee]

def total (l : Bounds) (s k : ℕ) : ℤ :=
  ((s-(k+1):ℕ):ℤ)*l.stay + (k:ℤ)*l.pre + l.last + ((178-s:ℕ):ℤ)*l.idle +
    2*((178-s:ℕ):ℤ)*l.d0 + 2*((s-(k+1):ℕ):ℤ)*l.d1

/-- The host columns were checked at order 179. Each active comparison
    increases by four when moving to 178. -/
def target (b : Bid) (s k : ℕ) (m : ℤ) : ℤ := b.target s k m - 4*(s:ℤ)*b.f

structure Fits (a : Direction) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  funded : a.funded
  off : ∀ x, ValidRow x → x.live = false → a.b.off s x ≤ l.idle
  stay : ∀ x, ValidRow x → x.live = true → a.b.surv m x + a.cost x ≤ l.stay
  pre : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 3*e+2*B-26 → a.b.selected m x true e B - a.fee x ≤ l.pre
  last : ∀ x, ValidRow x → x.live = true → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → 3*e+2*B-26 ≤ m → a.b.selected m x false e B - a.fee x ≤ l.last
  idle : ∀ d : ℕ, d ≤ 21 → a.b.line (k+1) false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ x.width →
    a.b.line (k+1) true i + a.b.line (k+1) true j ≤
      2*l.d1 + a.cost x + (a.penalty:ℤ)*bareGap x ((i:ℤ)+j)
  strict : total l s k < target a.b s k m

def Covered : Prop := ∀ s k : ℕ, 20+k ≤ s → s ≤ 178 → ∀ m : ℤ, -23 ≤ m → m ≤ 13 →
    ∃ a l, Fits a s k m l

#print axioms lineBound
end Erdos151.Cap21.Paired
