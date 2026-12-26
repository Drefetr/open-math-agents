import order67_lean.master.SmallCensus
import order67_lean.pathrank.Numbering

/-! Finite mask checks from WitnessOrder.FourTens, separated so they
can build independently of the graph transport. -/
namespace Erdos151.GeneralLower.Order27
open Erdos151.Order67 Erdos151.Order67.PathRank Erdos151.Order67.LowerDensity
open Erdos151.Order67.Master
open scoped Classical

namespace FourTens

def exits (r : List Nat) (z : Nat) (i : Fin r.length) :=
  (List.finRange r.length).countP fun j =>
    (r.get i).testBit j.val && !(z.testBit j.val)

def possible (r : List Nat) (z : Nat) :=
  (List.finRange r.length).all fun i =>
    !(z.testBit i.val) || decide (exits r z i ≤ 1)

def required (r : List Nat) (z : Nat) (i : Fin r.length) :=
  z.testBit i.val && decide (0 < exits r z i)

def fits (r : List Nat) (z t : Nat) :=
  (List.finRange r.length).all fun i =>
    !(required r z i) || t.testBit i.val

def avoid (r : List Nat) (t : Nat) :=
  let zs := (List.range (2^r.length)).filter fun z => z != 0 && possible r z
  (List.finRange r.length).all fun i =>
    zs.any fun z => !(z.testBit i.val) && fits r z t

def check (c : Small.Case) :=
  let r := c.rows
  r.length != 8 || (List.range (2^r.length)).all fun t =>
    decide (4 ≤ bits r.length t) || !avoid r t

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4000 in
theorem checked : Small.cases89.all check = true := by decide +kernel

end FourTens
end Erdos151.GeneralLower.Order27
