import order67_lean.master.Test124

/-! At two omitted link positions the mask gives the whole omission.
Use the induced path degrees and omitted excess to test the first
path price. -/
namespace Erdos151.Order67.Master.Price125
open PathRank Price124
open private fast from order67_lean.pathrank.SeedSlack

def score125 (mid : Bool) (v : Nat) : Int :=
  if mid then
    if v ≤ 5 then 4852 else if v = 6 then 3716 else if v = 7 then 2580
    else if v = 8 then 1680 else if v = 9 then 780 else if v = 10 then 116 else 0
  else
    if v ≤ 5 then 5176 else if v = 6 then 3980 else if v = 7 then 3020
    else if v = 8 then 2060 else if v = 9 then 1336 else if v = 10 then 612
    else if v = 11 then 124 else 0

def profit (g : Group) (l : Vec g) (p z : Nat) : Int :=
  ((List.finRange g.rows.length).map fun i =>
    if p.testBit i.val then
      score125 (decide (2 ≤ fast g.rows.length (g.rows.get i &&& p)))
        (7 + l i - fast g.rows.length (g.rows.get i &&& z))
    else 0).sum

def dropFee (g : Group) (l : Vec g) (z : Nat) : Int :=
  20 + 2*((g.rows.length : Int)-8) +
    ((List.finRange g.rows.length).map fun i =>
      if z.testBit i.val then
        2*(l i : Int) - fast g.rows.length (g.rows.get i &&& z)
      else 0).sum

def badPaths (g : Group) (m : Nat) (l u : Vec g) : Bool :=
  g.paths.any fun p =>
    let z := (List.finRange g.rows.length).foldl (pathStep g u p) (missing g m p)
    decide (2 < fast g.rows.length z) || (decide (2 ≤ fast g.rows.length z) &&
      decide (profit g l p z < 17032 + 1524*(dropFee g l z - 26)))

end Erdos151.Order67.Master.Price125
