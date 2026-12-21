import order67_lean.master.Wide37Book
import order67_lean.master.BusyContacts36

/-! Width-specific incidence prices at 38 highs. The low deficit is
charged on all lows. At a twelve with three zeros, the bound on double
groups can be used directly in the private-contact count. -/
namespace Erdos151.Order67.Master.Wide38
open Reduction Exterior41 LowerPrices Lower33
open Five36 (Prices Row)
open Five36.Sloped (Cell Rate shift)
open Wide36 (fee index tags edge)

open Wide37 (term busy bonus pairOk)

def allowance (cap t : Nat) : Int :=
  2*((t:Int)+max ((t:Int)+4) (min (cap:Int) t + 6)) - 4*(17+(t:Int))

def value (ia m cap : Nat) (b : Nat → Int → Nat) (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (u - fee ia s.d (s.b-s.t)) +
  (s.clip : Int) * (4 * (37-(s.t:Int)) - PurePrices.floor s.b s.t) +
  (s.single:Int)*m +
  (s.priv.map (fun i => (i.price : Int) * privateV 38 (index s) i)).sum +
  busy b s * allowance cap s.t

def checkRow (ia m cap : Nat) (b : Nat → Int → Nat) (p : Prices) (u : Int) (s : Row) : Bool :=
  decide (s.root = 0 ∨ 6 ≤ s.b ∧ s.b = s.d) &&
  decide (s.clip = 0 ∨ 10 ≤ s.b ∧ s.b ≤ 13) &&
  s.priv.all (allowed (index s)) &&
  decide (term p s + value ia m cap b u s ≤ 0)

def vertex (m : Nat) (z w : Int) (s : Row) (i : Rate) : Int :=
  let a := 29+(m:Int)-((s.b-s.t:Nat):Int)
  (i.price:Int) * (i.v*w+(i.u-i.v)*(522-z+21*m)-2*a*i.a-2*(66-(s.d:Int)-a)*i.b)

def checkOne (ia m : Nat) (z : Int) (cap : Nat) (b : Nat → Int → Nat)
    (p : Prices) (w : Int) (s : Cell) : Bool :=
  (s.rates.all fun i => decide (Wide36.allowed ia s.base i)) &&
    checkRow ia m cap b (shift p (s.rates.map (vertex m z w s.base)).sum) w s.base

open Wide36 (tilt)

def pos (m : Nat) (z : Int) (P : Prices) (k w : Int) : Int :=
  29*P.a + (38-(m:Int))*(P.h+k*w) + (m:Int)*P.mx + (P.m:Int)*z + (P.w:Int)*w

def cellsOk (ia m : Nat) (z : Int) (cap : Nat) (b : Nat → Int → Nat)
    (P : Prices) (k l u : Int) (cells : List Cell) : Bool :=
  decide (0 < pos m z P k l ∧ 0 < pos m z P k u) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne ia m z cap b (tilt P k l) l) &&
  cells.all (checkOne ia m z cap b (tilt P k u) u)

def Band (m : Nat) (z : Int) (cap : Nat) (l u : Int) : Prop :=
  ∃ (P : Prices) (b : Nat → Int → Nat) (k : Int) (cells : List Cell),
    cellsOk 1 m z cap b P k l u cells = true ∧ pairOk b cells cells = true

end Erdos151.Order67.Master.Wide38
