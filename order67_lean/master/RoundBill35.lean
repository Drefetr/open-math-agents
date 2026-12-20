import order67_lean.master.BusySparse35

/-! Three integral bounds on the sum of neighbour weights at width 1378. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy.Rounded
open PurePrices

structure Fees where
  a : Nat
  b : Nat
  c : Nat

def cut (d t : Nat) : Int :=
  if d = 11 ∧ t = 8 then 238 else if d = 12 ∧ t = 8 then 261
  else if d = 12 ∧ t = 9 then 262 else 0

def price (j : Fees) (d t : Nat) : Int :=
  if d = 11 ∧ t = 8 then j.a else if d = 12 ∧ t = 8 then j.b
  else if d = 12 ∧ t = 9 then j.c else 0

def deficit (b d : Nat) : Int := if 6 ≤ b then 0 else 13 - (d:Int)

def weight (b d : Nat) : Int := (d:Int) + b - deficit b d

def adjusted (b : Book) (j : Fees) (s t : Cell) : Int :=
  arc b s t - price j s.base.b s.base.t * weight t.base.b t.base.d

def valid (b : Book) (j : Fees) (P : Prices) (cells : List Cell) (q : Nat) (g : Int) : Bool :=
  decide (0 < 32*P.a + 35*P.h + P.m*278 + ((P.w:Int)+g)*1378 + (q:Int)*22) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (fun s => checkOne b (Spend34.Sloped.shift P
    (price j s.base.b s.base.t * cut s.base.b s.base.t)) q g 22 1378 s) &&
  cells.all (fun s => cells.all (fun t => decide (adjusted b j s t + adjusted b j t s ≤ 0)))

def Accepts : Prop :=
  ∃ b j P cells q g, SparseGood 1 b ∧ valid b j P cells q g = true

end Erdos151.Order67.Master.Spend35.Sloped.Busy.Rounded
