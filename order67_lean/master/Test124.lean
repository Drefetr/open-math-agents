import order67_lean.master.Fee124
import order67_lean.master.StarLabels28

/-! A finite branch certificate for an eight- or nine-link.
Each branch splits an interval of possible excesses at one position.
A leaf proves the charge directly or forces closed stars. -/
namespace Erdos151.Order67.Master.Price124
open PathRank
open private fast from order67_lean.pathrank.SeedSlack

abbrev Vec (g : Group) := Fin g.rows.length → Nat
def full (g : Group) := 2^g.rows.length - 1
def missing (g : Group) (m p : Nat) := full g ^^^ (p ||| m)
def good (g : Group) (m : Nat) : Bool :=
  g.paths.all fun p => decide (fast g.rows.length (missing g m p) ≤ 2)
def pdeg (g : Group) (i : Fin g.rows.length) := fast g.rows.length (g.rows.get i)
def hdeg (g : Group) (m : Nat) (i : Fin g.rows.length) := fast g.rows.length (g.rows.get i &&& m)
def big (g : Group) (m : Nat) (i : Fin g.rows.length) : Bool :=
  decide (5 ≤ pdeg g i) ||
  (g.rows.length == 8 && !SmallStar.compatible g m i)

def base (g : Group) (m : Nat) : Vec g := fun i =>
  if m.testBit i.val then if big g m i then 2 else 1 else 0
def ceil (g : Group) (m : Nat) : Vec g := fun i => if m.testBit i.val then 4 else 0
def fee (g : Group) (m : Nat) (i : Fin g.rows.length) (w : Nat) :=
  bill g.rows.length (8+w) (pdeg g i) (hdeg g m i)
def target (g : Group) : Int := 31 - 36*((g.rows.length : Int)-8)
def due (g : Group) (m : Nat) (l : Vec g) : Int :=
  ((List.finRange g.rows.length).map fun i => fee g m i (l i)).sum

def tighten (g : Group) (m : Nat) (l u : Vec g) (gap : Int) : Vec g := fun i =>
  let bound := gap + fee g m i (l i)
  min (u i) (if fee g m i 4 < bound then 4 else if fee g m i 3 < bound then 3
    else if fee g m i 2 < bound then 2 else 1)

def step (g : Group) (u : Vec g) (z : Nat) (j : Fin g.rows.length) : Nat :=
  if z.testBit j.val then z else if u j ≤ fast g.rows.length (g.rows.get j &&& z)
    then z ||| (2 ^ j.val) else z

def close (g : Group) (u : Vec g) (z : Nat) : Nat → Bool
  | 0 => z == full g
  | n+1 =>
    if z == full g then true else
      let t := (List.finRange g.rows.length).foldl (step g u) z
      if t == z then false else close g u t n

def start (g : Group) (m : Nat) (u : Vec g) (i : Fin g.rows.length) : Bool :=
  let lights := full g ^^^ m
  (g.rows.length == 8 || decide (1 ≤ fast g.rows.length (g.rows.get i &&& lights))) &&
    close g u (lights ||| (2 ^ i.val)) 9

noncomputable def rem2 (g : Group) (l : Vec g) : Int :=
  248 + g.ordered - 2*((List.finRange g.rows.length).map (fun i => 8+(l i:Int))).sum

noncomputable def accept (g : Group) (m : Nat) (l u : Vec g) : Bool :=
  let I := List.finRange g.rows.length
  (decide (rem2 g l ≤ 128) && I.any (start g m u)) ||
    (g.rows.length == 8 && I.all (start g m u))

def pathStep (g : Group) (u : Vec g) (p z : Nat) (j : Fin g.rows.length) : Nat :=
  if p.testBit j.val then z else step g u z j

def badPaths (g : Group) (m : Nat) (l u : Vec g) : Bool :=
  g.paths.any fun p =>
    let z := (List.finRange g.rows.length).foldl (pathStep g u p) (missing g m p)
    decide (2 < fast g.rows.length z) || (decide (2 ≤ fast g.rows.length z) &&
      (List.finRange g.rows.length).any fun i => p.testBit i.val &&
        decide (fast g.rows.length (g.rows.get i &&& z) < l i))

inductive Tree where
  | leaf
  | fork (i t : Nat) (a b : Tree)

noncomputable def test (g : Group) (m : Nat) (l u : Vec g) : Tree → Bool
  | .leaf =>
    let gap := target g - due g m l
    let hi := tighten g m l u gap
    decide (gap ≤ 0) || (accept g m l hi || badPaths g m l hi)
  | .fork j t a b =>
    test g m l (fun i => if i.val = j then min (u i) t else u i) a &&
    test g m (fun i => if i.val = j then max (l i) (t+1) else l i) u b

noncomputable def run (g : Group) : List Nat → List Tree → Bool
  | [], _ => true
  | m::ms, ts => if good g m then
      match ts with
      | [] => false
      | t::rest => test g m (base g m) (ceil g m) t && run g ms rest
    else run g ms ts

noncomputable def batch : List Group → List (List Tree) → Bool
  | [], _ => true
  | _::_, [] => false
  | g::gs, t::ts => run g g.masks t && batch gs ts

def Valid (g : Group) : Prop :=
  ∀ m ∈ g.masks, good g m = true → ∃ t, test g m (base g m) (ceil g m) t = true

end Erdos151.Order67.Master.Price124
