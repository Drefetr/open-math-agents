import order67_lean.pathrank.SeedSlack
import Batteries.Tactic.OpenPrivate

/-! A sufficient elimination test at a nine-centre. Assume every heavy
link position could have degree ten. Each step with two neighbours
already lost forces another deletion. -/
namespace Erdos151.Order67.Master.SmallStar
open PathRank
open private fast from order67_lean.pathrank.SeedSlack

def step (g : Group) (z : Nat) (j : Fin g.rows.length) : Nat :=
  if z.testBit j.val then z else
    if 2 ≤ fast 9 (g.rows.get j &&& z) then z ||| (2 ^ j.val) else z

def close (g : Group) (z : Nat) : Nat → Bool
  | 0 => z == 511
  | n+1 =>
    if z == 511 then true else
      let t := (List.finRange g.rows.length).foldl (step g) z
      if t == z then false else close g t n

def start (g : Group) (m : Nat) (i : Fin g.rows.length) : Bool :=
  let lights := 511 ^^^ m
  decide (1 ≤ fast 9 (g.rows.get i &&& lights)) &&
    close g (lights ||| (2 ^ i.val)) 7

end Erdos151.Order67.Master.SmallStar
