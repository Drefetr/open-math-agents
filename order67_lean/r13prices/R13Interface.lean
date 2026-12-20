import order67_lean.exterior41.Exterior41

namespace Erdos151.Order67.R13
open Reduction Exterior41

/-- Root degree and sorted tokens, with all repetitions retained. -/
abbrev Row := Nat × List Nat
/-- Source excess, target excess, common-degree code, threshold.
The three negative sentinel keys are handled by Exterior41.A and C, with B = 0. -/
abbrev Rate := Nat → Nat → Nat → Nat → Int

def PositiveRates (r : Rate) : Prop :=
  ∀ a b k i, 1 ≤ i → i ≤ 9 → 0 ≤ r a b k i

def demand (t : Nat) := t % 10
def supply (t : Nat) := t / 10 % 10
def code (t : Nat) := t / 100 % 1048576
def other (t : Nat) := t / 100 / 1048576
def common (t : Nat) : Nat :=
  ((List.range 5).map fun i => code t / 16^i % 16).sum

def skew (r : Rate) (a b k : Nat) : Int :=
  if a < b then r a b k 0 else if b < a then -(r b a k 0) else 0

def sumInt : List Int → Int
  | [] => 0
  | x :: xs => x + sumInt xs

def pay (r : Rate) (a b k n : Nat) : Int :=
  sumInt ((List.range (min n 9)).map fun i => r a b k (i+1))

def charge (r : Rate) (d t : Nat) : Int :=
  let a := d - 8
  let b := other t
  let k := code t
  skew r a b k + pay r a b k (supply t) - pay r b a k (demand t)

def links (ts : List Nat) : Int := ((ts.map common).sum : Nat)
def net (r : Rate) (d : Nat) (ts : List Nat) : Int := sumInt (ts.map (charge r d))

def book (rows : List Row) (r : Rate) : Catalogue :=
  fun d l v => ∃ ts, (d, ts) ∈ rows ∧ l = links ts ∧ v = net r d ts

def Survival (G : Host) (rows : List Row) (r : Rate) : Prop :=
  ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Starts Q → Covers (book rows r) Q

theorem joinInputs {G : Host} {rows : List Row} {r : Rate}
    (groups : ∀ Q, Witness G Q → order Q ≤ 26 → PrivateInput G Q)
    (failure : ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q)
    (survives : Survival G rows r) (priced : Nonpositive (book rows r)) :
    Inputs G (book rows r) :=
  ⟨groups, failure, survives, priced⟩

end Erdos151.Order67.R13
