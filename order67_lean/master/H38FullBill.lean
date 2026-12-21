import order67_lean.master.H38Rates
import order67_lean.master.Five36Bill
import order67_lean.master.SmallGeometry35
import order67_lean.master.Seven36Width

/-! A single high with marked contacts, all lows active. -/
namespace Erdos151.Order67.Master.H38Full
open Reduction Exterior41 Lower33 LowerPrices
open Five36 (Prices Row tags term)
open Five36.Sloped (Rate shift edge)

structure Cell where
  base : Row
  rates : List Rate
  mixed : Nat

def factor (top : Nat) : Int := if top ≤ 24 then 1 else 7
def rebate (top : Nat) : Int := if top ≤ 24 then 0 else 1
def fee (top d r : Nat) : Int :=
  if top ≤ 24 then (if r = 0 then min (min (minimum12 d 0) (minimum12 d 1)) (minimum12 d 2) else Small35.floor 2 d r) else sevenFloor top d (r-1) 0

def value (top : Nat) (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (factor top * u - fee top s.d (s.b-s.t)) +
  (s.clip : Int) * (4 * (37-(s.t:Int)) - PurePrices.floor s.b s.t) +
  (s.single:Int) * (-H38.debit s.t) +
  (s.priv.map (fun i => (i.price : Int) * privateV 38 s.index i)).sum

def charge (top : Nat) (s t : Row) : Int :=
  -(if 6 ≤ t.b then s.highRate else s.lowRate) +
  (s.root : Int) * (-((factor top * 2) * ((t.d : Int)+t.b)) + rebate top * ((t.b-t.t:Nat):Int)) +
  (s.clip : Int) * (2 * ((t.b:Int) - t.t)) +
  (s.single:Int) * H38.credit t.b t.t +
  (s.priv.map (fun i => (i.price : Int) * privateB s.index t.index i)).sum

def checkRow (top : Nat) (p : Prices) (u : Int) (s : Row) : Bool :=
  decide (s.root = 0 ∨ 6 ≤ s.b ∧ s.b = s.d) &&
  decide (s.clip = 0 ∨ 10 ≤ s.b ∧ s.b ≤ 13) &&
  decide (s.single = 0 ∨ s.b = 12) &&
  s.priv.all (allowed s.index) &&
  decide (term p s + value top u s ≤ 0)

open Spend34 (supports)
def allowed (top : Nat) (s : Row) (i : Rate) : Prop :=
  6 ≤ s.b ∧ s.d = s.b ∧ top ≤ 24 ∧ s.t+2 ≤ s.b ∧ i.v ≤ i.u ∧ 0 ≤ i.v ∧
    supports (66-s.d) i.u i.a ∧ supports (66-s.d) i.v i.b

instance (top : Nat) (s : Row) (i : Rate) : Decidable (allowed top s i) := by unfold allowed; infer_instance

def vertex (w : Int) (s : Row) (i : Rate) : Int :=
  let a := 29-((s.b-s.t:Nat):Int)
  (i.price:Int) * (i.v*w+(i.u-i.v)*(491+((s.b-s.t:Nat):Int))-2*a*i.a-2*(66-(s.d:Int)-a)*i.b)

def cost (top : Nat) (s t : Cell) : Int := charge top s.base t.base + (s.rates.map (edge t.base)).sum -
    (if 6 ≤ t.base.b ∧ t.base.d ≠ t.base.b then (s.mixed:Int) else 0)

def checkOne (top : Nat) (p : Prices) (w : Int) (s : Cell) : Bool :=
  (s.rates.all fun i => decide (allowed top s.base i)) &&
    checkRow top (shift p ((s.rates.map (vertex w s.base)).sum + (s.mixed:Int))) w s.base

def tilt (P : Prices) (k w : Int) : Prices := {P with h := P.h + k*w}

def pos (z : Int) (P : Prices) (k w : Int) : Int :=
  29*P.a + 37*(P.h+k*w) + P.mx + (P.m:Int) * (232+z) + (P.w:Int)*w

def cellsOk (z : Int) (top : Nat) (P : Prices) (k l u : Int) (cells : List Cell) : Bool :=
  decide (0 < pos z P k l ∧ 0 < pos z P k u) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne top (tilt P k l) l) &&
  cells.all (checkOne top (tilt P k u) u)

def pairOk (top : Nat) (a b : List Cell) : Bool :=
  a.all (fun s => b.all (fun t => decide (cost top s t + cost top t s ≤ 0)))

theorem pair_append {top : Nat} {a b : List Cell} (aa : pairOk top a a = true)
    (ab : pairOk top a b = true) (bb : pairOk top b b = true) :
    pairOk top (a ++ b) (a ++ b) = true := by
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq,List.mem_append] at *
  rintro i (ia|ib) j (ja|jb)
  · exact aa _ ia _ ja
  · exact ab _ ia _ jb
  · rw [Int.add_comm]
    exact ab _ ja _ ib
  exact bb _ ib _ jb

def Band (z : Int) (top : Nat) (l u : Int) : Prop :=
  ∃ (P : Prices) (k : Int) (cells : List Cell),
    cellsOk z top P k l u cells = true ∧ pairOk top cells cells = true

end Erdos151.Order67.Master.H38Full
