import order67_lean.exterior41.Exterior41

/-! The four signed integer objectives. Only positive-threshold rates
use natural coefficients. A zero-threshold transfer is skew and the
excess price may be signed. -/
namespace Erdos151.Order67.Floor125
open Reduction Exterior41

inductive Mode where
  | early | strict | few | many
  deriving DecidableEq

def Mode.joint : Mode → Bool
  | .early => false
  | _ => true

structure Coeff where
  a : Int
  b : Int
  c : Int
  light : Int

def coeff : Mode → Coeff
  | .early => ⟨21296120, 18266602, 1957418, 0⟩
  | .strict => ⟨65616822, 56022191, 5809613, 0⟩
  | .few => ⟨352387238, 270721509, 19416244, -105379501⟩
  | .many => ⟨11109046, 14466397, 2593685, 14466397⟩

def margin : Mode → Int
  | .early => 26997180
  | .strict => 13801760
  | .few => 8331130
  | .many => 10616302

def Applies : Mode → Int → Int → Nat → Prop
  | .early, m, _, _ => m ≤ 123
  | .strict, m, t, _ => m = 124 ∧ m < t
  | .few, m, _, l => m = 124 ∧ l ≤ 8
  | .many, m, _, l => m = 124 ∧ 12 ≤ l

/-- The sign of b is immaterial at 124 edges. -/
theorem exact_excess (b m : Int) (hm : m = 124) :
    b * (2*m - 8*27) = 32*b := by
  rw [hm,show (2*124 - 8*27 : Int) = 32 by decide,Int.mul_comm]

def lower (p : Coeff) (m t : Int) (l : Nat) : Int :=
  27*p.a - p.b * (2*m - 8*27) + p.c * (6*t - 3*(2*m)) + l*p.light

theorem positive (i : Mode) {m t : Int} {l : Nat} (r : m ≤ t) (hc : Applies i m t l) :
    0 < margin i ∧ margin i ≤ lower (coeff i) m t l := by
  cases i <;> simp only [Applies,margin,lower,coeff] at * <;> omega

def scalar (p : Coeff) (d : Nat) (link net : Int) : Int :=
  p.a - p.b * ((d : Int) - 8) + p.c * (link - 3*d) +
    (if d = 8 then p.light else 0) + net

/-- A sorted search tree for compressed price keys. A malformed tree
could change the objective, but never the cancellation theorem. -/
inductive Book where
  | nil
  | node (key : Nat) (base : Int) (steps : List (Nat × Nat)) (left right : Book)

def Book.find (k : Nat) : Book → Int × List (Nat × Nat)
  | .nil => (0, [])
  | .node n b r x y =>
    if k = n then (b,r) else if k < n then x.find k else y.find k

def lookup (book : Book) (a b h : Nat) := book.find ((5*a+b)*1048576+h)

def transfer (book : Book) (a b h : Nat) : Int :=
  if a < b then (lookup book a b h).1
  else if b < a then -(lookup book b a h).1 else 0

def cumulative (n : Nat) : List (Nat × Nat) → Int
  | [] => 0
  | (r,v) :: xs => (if r ≤ n then (v : Int) else 0) + cumulative n xs

def payment (book : Book) (a b h n : Nat) :=
  cumulative n (lookup book a b h).2

theorem cumulative_mono (xs : List (Nat × Nat)) {i j : Nat} (le : i ≤ j) :
    cumulative i xs ≤ cumulative j xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    obtain ⟨r,v⟩ := x
    simp only [cumulative]
    split <;> split <;> omega

theorem opposite (book : Book) (a b h : Nat) :
    transfer book a b h + transfer book b a h = 0 := by
  unfold transfer
  (repeat' split) <;> omega

structure Ticket where
  b : Nat
  h : Nat
  common : Nat
  give : Nat
  need : Nat

def digitSum (h : Nat) : Nat :=
  h % 16 + h / 16 % 16 + h / 256 % 16 + h / 4096 % 16 + h / 65536 % 16

def unpack (t : Nat) : Ticket :=
  let h := t / 100 % 1048576
  ⟨t / 104857600, h, digitSum h, t / 10 % 10, t % 10⟩

def net (book : Book) (a : Nat) (t : Ticket) : Int :=
  transfer book a t.b t.h + payment book a t.b t.h t.give - payment book t.b a t.h t.need

abbrev Raw := List Nat

noncomputable def linkOf (r : Raw) := ((r.map unpack).map (fun t => (t.common : Int))).sum
noncomputable def netOf (book : Book) (d : Nat) (r : Raw) := ((r.map unpack).map (net book (d-8))).sum

noncomputable def rowScore (i : Mode) (book : Book) (d : Nat) (r : Raw) :=
  scalar (coeff i) d (linkOf r) (netOf book d r)

end Erdos151.Order67.Floor125
