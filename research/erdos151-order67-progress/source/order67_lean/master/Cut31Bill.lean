import order67_lean.master.SlopeBill34
import order67_lean.master.PureBill
/-! A dual certificate for a fixed interval of widths of the 36-high, one mixed vertex case.
The same incidence rates occur in the vertex and bare-edge columns. -/
namespace Erdos151.Order67.Master.Cut31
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
  (s.clip : Int) * (4 * (35-(s.t:Int)) - PurePrices.floor s.b s.t) + (s.single : Int) +
  (s.priv.map (fun i => (i.price : Int) * privateV 36 s.index i)).sum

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

namespace Sloped
open Spend34 (supports)
structure Rate where
  u : Int
  v : Int
  a : Int
  b : Int
  price : Nat

structure Cell where
  base : Row
  rates : List Rate

def allowed (s : Row) (i : Rate) : Prop :=
  6 ≤ s.b ∧ s.d = s.b ∧ s.t < s.b ∧ i.v ≤ i.u ∧ 0 ≤ i.v ∧
    supports (66-s.d) i.u i.a ∧ supports (66-s.d) i.v i.b

instance (s : Row) (i : Rate) : Decidable (allowed s i) := by unfold allowed; infer_instance

def vertex (M : Int) (w : Int) (s : Row) (i : Rate) : Int :=
  let a := 31-((s.b-s.t:Nat):Int)
  (i.price:Int) * (i.v*w+(i.u-i.v)*((806-M)+((s.b-s.t:Nat):Int))-2*a*i.a-2*(66-(s.d:Int)-a)*i.b)

def edge (t : Row) (i : Rate) : Int :=
  (i.price:Int) * (-(2*i.v*((t.d:Int)+t.b)) -
    2*(i.u-i.v)*(((t.b-t.t:Nat):Int) + if 6 ≤ t.b then 0 else (t.d:Int)))

def shift (p : Prices) (k : Int) : Prices :=
  {p with a := p.a+k, h := p.h+k, mx := p.mx+k}

def cost (s t : Cell) : Int := charge s.base t.base + (s.rates.map (edge t.base)).sum

def checkOne (M : Int) (p : Prices) (w : Int) (s : Cell) : Bool :=
  (s.rates.all fun i => decide (allowed s.base i)) &&
    checkRow (shift p (s.rates.map (vertex M w s.base)).sum) w s.base

def valid (M : Int) (p : Prices) (cells : List Cell) (l w : Int) : Bool :=
  decide (0 < 31*p.a + 35*p.h + p.mx + p.m * M + (p.w:Int)*l) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne M p w) &&
  cells.all (fun s => cells.all (fun t => decide (cost s t + cost t s ≤ 0)))

def Accepts (M : Int) (l w : Int) : Prop := ∃ p cells, valid M p cells l w = true

end Sloped
end Erdos151.Order67.Master.Cut31
