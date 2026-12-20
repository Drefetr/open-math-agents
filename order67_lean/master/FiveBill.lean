import order67_lean.master.PureBill
/-! A dual certificate for a fixed interval of widths of the 34-high, one mixed vertex case.
The same incidence rates occur in the vertex and bare-edge columns. -/
namespace Erdos151.Order67.Master.FivePrices
open Reduction Exterior41 Lower33 LowerPrices

structure Row where
  b : Nat
  t : Nat
  d : Nat
  highRate : Int
  lowRate : Int
  root : Nat
  clip : Nat
  single : Nat
  priv : List PrivateRate

structure Prices where
  a : Int
  h : Int
  mx : Int
  m : Nat
  w : Nat
  rows : List Row

def Row.index (s : Row) : Key := ⟨s.b,s.t,decide (s.b ≤ 5),s.d == s.b⟩

def term (p : Prices) (s : Row) : Int :=
  (if 6 ≤ s.b then (if s.d = s.b then p.h else p.mx) else p.a) +
    (p.m:Int)*(if 6 ≤ s.b then 0 else (s.d : Int)-s.b) + (p.w : Int)*((s.d : Int)+s.b)

def value (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (u - PurePrices.fee false s.d (s.b-s.t)) +
  (s.clip : Int) * (4 * (33-(s.t:Int)) - PurePrices.floor s.b s.t) + (s.single : Int) +
  (s.priv.map (fun i => (i.price : Int) * privateV 34 s.index i)).sum

def charge (s t : Row) : Int :=
  -(if 6 ≤ t.b then s.highRate else s.lowRate) +
  (s.root : Int) * (-(2 * ((t.d : Int)+t.b))) +
  (s.clip : Int) * (2 * ((t.b:Int) - t.t)) -
  (if 6 ≤ t.b ∧ t.d ≠ t.b then (s.single : Int) else 0) +
  (s.priv.map (fun i => (i.price : Int) * privateB s.index t.index i)).sum

def Row.tag (s : Row) := (s.b,s.t,s.d)

def tags : List (Nat × Nat × Nat) :=
  (List.range 14).flatMap fun b =>
  (List.range (b+1)).flatMap fun t =>
    if b ≤ 5 then (List.range (6-b)).map fun i => (b,t,b+8+i)
    else if b ≤ 8 then (b,t,b) :: ((List.range (9-b)).map fun i => (b,t,b+5+i))
    else if 10 ≤ b ∧ 17 + t < 2*b then [] else [(b,t,b)]

def checkRow (p : Prices) (u : Int) (s : Row) : Bool :=
  decide (s.root = 0 ∨ 6 ≤ s.b ∧ s.b = s.d) &&
  decide (s.clip = 0 ∨ 10 ≤ s.b ∧ s.b ≤ 13) &&
  s.priv.all (allowed s.index) &&
  decide (term p s + value u s ≤ 0)

def valid (p : Prices) (l u : Int) : Bool :=
  decide (0 < 33*p.a + 33*p.h + p.mx + p.m * 287 + (p.w:Int)*l) &&
  (p.rows.map Row.tag == tags) &&
  p.rows.all (checkRow p u) &&
  p.rows.all (fun s => p.rows.all (fun t => decide (charge s t + charge t s ≤ 0)))

def Accepts (l u : Int) : Prop := ∃ p, valid p l u = true

end Erdos151.Order67.Master.FivePrices
