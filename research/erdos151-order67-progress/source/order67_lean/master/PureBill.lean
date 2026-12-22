import order67_lean.master.Initial34
import order67_lean.master.OmitLoss

/-! A dual certificate for a fixed interval of widths of the pure 33-high case.
The same incidence rates occur in the vertex and bare-edge columns. -/
namespace Erdos151.Order67.Master.PurePrices
open Reduction Exterior41 Lower33 LowerPrices

structure Row where
  b : Nat
  t : Nat
  d : Nat
  highRate : Int
  lowRate : Int
  root : Nat
  clip : Nat
  priv : List PrivateRate

structure Prices where
  a : Int
  h : Int
  m : Int
  w : Nat
  rows : List Row

def fee (g : Bool) (d r : Nat) : Int :=
  4*(ComparisonFloors.val Selection32.reduced12 (66-d) : Int) +
    (if r = 0 then min (0:Int) (4*(ComparisonFloors.val Selection32.reduced12 (65-d):Int) + 16 -
      4*(ComparisonFloors.val Selection32.reduced12 (66-d):Int))
    else if g then 2*omitGain (2*(r:Int)-5) else 0)

def Row.index (s : Row) : Key := ⟨s.b,s.t,decide (s.b ≤ 5),s.d == s.b⟩

def floor (b t : Nat) : Int :=
  if b = 10 then 124 else if b = 11 then (if t ≤ 6 then 148 else 146)
  else if b = 12 then 166 else 186

def term (p : Prices) (s : Row) : Int :=
  (if 6 ≤ s.b then p.h else p.a) + p.m*((s.d : Int)-s.b) + (p.w : Int)*((s.d : Int)+s.b)

def value (g : Bool) (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (u - fee g s.d (s.b-s.t)) +
  (s.clip : Int) * (4 * (32-(s.t:Int)) - floor s.b s.t) +
  (s.priv.map (fun i => (i.price : Int) * privateV 33 s.index i)).sum

def charge (s t : Row) : Int :=
  -(if 6 ≤ t.b then s.highRate else s.lowRate) +
  (s.root : Int) * (-(2 * ((t.d : Int)+t.b))) +
  (s.clip : Int) * (2 * ((t.b:Int) - t.t)) +
  (s.priv.map (fun i => (i.price : Int) * privateB s.index t.index i)).sum

def Row.tag (s : Row) := (s.b,s.t,s.d)

def tags : List (Nat × Nat × Nat) :=
  (List.range 14).flatMap fun b =>
  (List.range (b+1)).flatMap fun t =>
    if b ≤ 5 then ((List.range (6-b)).map fun i => (b,t,b+8+i))
    else if b = 13 ∧ t < 9 then [] else [(b,t,b)]

def checkRow (p : Prices) (g : Bool) (u : Int) (s : Row) : Bool :=
  decide (s.root = 0 ∨ 6 ≤ s.b) &&
  decide (s.clip = 0 ∨ 10 ≤ s.b ∧ s.b ≤ 13) &&
  s.priv.all (allowed s.index) &&
  decide (term p s + value g u s ≤ 0)

def valid (p : Prices) (e : Int) (g : Bool) (l u : Int) : Bool :=
  decide (0 < 34*p.a + 33*p.h + p.m * (272+e) + (p.w:Int)*l) &&
  (p.rows.map Row.tag == tags) &&
  p.rows.all (checkRow p g u) &&
  p.rows.all (fun s => p.rows.all (fun t => decide (charge s t + charge t s ≤ 0)))

def Accepts (e : Int) (g : Bool) (l u : Int) : Prop := ∃ p, valid p e g l u = true

end Erdos151.Order67.Master.PurePrices
