import order67_lean.master.Start124

/-! Track the entire forced set, including starts where some positions
survive. The loss is measured in ordered incidences. -/
namespace Erdos151.Order67.Master.Price125
open PathRank Price124
open private fast from order67_lean.pathrank.SeedSlack

def grow (g : Group) (u : Vec g) (z : Nat) : Nat → Nat
  | 0 => z
  | n+1 =>
    let t := (List.finRange g.rows.length).foldl (step g u) z
    if t == z then z else grow g u t n

def item (g : Group) (l : Vec g) (z : Nat) (i : Fin g.rows.length) : Int :=
  if z.testBit i.val then 2*(7+(l i:Int)) - fast g.rows.length (g.rows.get i &&& z) else 0

def lost (g : Group) (l : Vec g) (z : Nat) : Int :=
  2*(g.rows.length:Int) + ((List.finRange g.rows.length).map (item g l z)).sum

def blocked (g : Group) (m : Nat) (l u : Vec g) (i : Fin g.rows.length) : Bool :=
  let lights := full g ^^^ m
  (g.rows.length == 8 || decide (1 ≤ fast g.rows.length (g.rows.get i &&& lights))) &&
    decide (120 < lost g l (grow g u (lights ||| (2 ^ i.val)) 9))

def badStar (g : Group) (m : Nat) (l u : Vec g) : Bool :=
  let I := List.finRange g.rows.length
  I.any (blocked g m l u) || (g.rows.length == 8 && I.all (start g m u))

end Erdos151.Order67.Master.Price125
