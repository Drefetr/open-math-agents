import order67_lean.master.Fee125

/-! Bound each transfer over a rectangle of possible neighbour degrees.
Common neighbours of degree ten or more are bounded using two masks.
Intervals have at most five possible excesses at each position. -/
namespace Erdos151.Order67.Master.Price125
open PathRank
open Price124 (Vec pdeg hdeg)
open private fast from order67_lean.pathrank.SeedSlack

def rare (g : Group) (m : Nat) (u : Vec g) : Bool :=
  (g.rows == [216,480,480,289,289,30,7,7,30]) && (m == 511) &&
    (List.finRange g.rows.length).all (fun i => decide (u i ≤ 1))

def span (f : Nat → Int) (lo : Nat) : Nat → Int
  | 0 => f lo
  | n+1 => min (f (lo + (n+1))) (span f lo n)

def mask {g : Group} (l : Vec g) : Nat :=
  (List.finRange g.rows.length).foldr
    (fun i t => if 2 ≤ l i then t ||| (2^i.val) else t) 0

def shared (g : Group) (l : Vec g) (i : Fin g.rows.length) : Nat :=
  fast g.rows.length (g.rows.get i &&& mask (g := g) l)

def field (g : Group) (m : Nat) (l u : Vec g) (i : Fin g.rows.length) (ex : Nat) : Int :=
  let j := hdeg g m i
  let a := shared g l i
  span (fun h => bill g.rows.length (8+ex) (pdeg g i - j) (j-h) h) a (shared g u i - a)

def floorAt (g : Group) (m : Nat) (l u : Vec g) (i : Fin g.rows.length) : Int :=
  span (field g m l u i) (l i) (u i - l i)

noncomputable def goal (g : Group) : Int :=
  A - B*((g.rows.length : Int)-8) - tri*(g.ordered - 3*(g.rows.length : Int))

noncomputable def gap (g : Group) (m : Nat) (l u : Vec g) : Int :=
  goal g - ((List.finRange g.rows.length).map (floorAt g m l u)).sum

noncomputable def narrow (g : Group) (m : Nat) (l u : Vec g) : Vec g := fun i =>
  let threshold := gap g m l u + floorAt g m l u i
  if 4 ≤ u i ∧ field g m l u i 4 < threshold then 4
  else if 3 ≤ u i ∧ field g m l u i 3 < threshold then 3
  else if 2 ≤ u i ∧ field g m l u i 2 < threshold then 2
  else min (u i) 1

end Erdos151.Order67.Master.Price125
