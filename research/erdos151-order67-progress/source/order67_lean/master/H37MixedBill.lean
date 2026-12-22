import order67_lean.master.H37Rates
import order67_lean.master.Five35Geometry
import order67_lean.master.SevenDrop

/-! Seven copies of the width test retain the neighbour credit in
the second deletion. The bare-edge rates are common across widths. -/
namespace Erdos151.Order67.Master.H37Mixed
open Reduction Exterior41 Lower33 LowerPrices
open Five35 (Prices Row tags term)

def value (top : Nat) (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (7*u - sevenFloor top s.d (s.b-s.t) 0) +
  (s.clip : Int) * (4 * (36-(s.t:Int)) - PurePrices.floor s.b s.t) + (s.single : Int) * (-H37.debit s.t) +
  (s.priv.map (fun i => (i.price : Int) * privateV 37 s.index i)).sum

def charge (s t : Row) : Int :=
  -(if 6 ≤ t.b then s.highRate else s.lowRate) +
  (s.root : Int) * (-(14 * ((t.d : Int)+t.b)) + ((t.b-t.t:Nat):Int)) +
  (s.clip : Int) * (2 * ((t.b:Int) - t.t)) +
  (s.single:Int) * H37.credit t.b t.t +
  (s.priv.map (fun i => (i.price : Int) * privateB s.index t.index i)).sum

def checkRow (top : Nat) (p : Prices) (u : Int) (s : Row) : Bool :=
  decide (s.root = 0 ∨ 6 ≤ s.b ∧ s.b = s.d) &&
  decide (s.clip = 0 ∨ 10 ≤ s.b ∧ s.b ≤ 13) &&
  decide (s.single = 0 ∨ s.b = 12) &&
  s.priv.all (allowed s.index) &&
  decide (term p s + value top u s ≤ 0)

def tilt (P : Prices) (k w : Int) : Prices := {P with h := P.h + k*w}

def pos (z : Int) (P : Prices) (k w : Int) : Int :=
  30*P.a + 36*(P.h+k*w) + P.mx + (P.m:Int) * (240+z) + (P.w:Int)*w

def cellsOk (z : Int) (top : Nat) (P : Prices) (k l u : Int) (cells : List Row) : Bool :=
  decide (0 < pos z P k l ∧ 0 < pos z P k u) &&
  (cells.map (fun s => s.tag) == tags) &&
  cells.all (checkRow top (tilt P k l) l) &&
  cells.all (checkRow top (tilt P k u) u)

def pairOk (a b : List Row) : Bool :=
  a.all (fun s => b.all (fun t => decide (charge s t + charge t s ≤ 0)))

theorem pair_append {a b : List Row} (aa : pairOk a a = true)
    (ab : pairOk a b = true) (bb : pairOk b b = true) :
    pairOk (a ++ b) (a ++ b) = true := by
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq,List.mem_append] at *
  rintro i (ia|ib) j (ja|jb)
  · exact aa _ ia _ ja
  · exact ab _ ia _ jb
  · rw [Int.add_comm]
    exact ab _ ja _ ib
  exact bb _ ib _ jb

def Band (z : Int) (top : Nat) (l u : Int) : Prop :=
  ∃ (P : Prices) (k : Int) (cells : List Row),
    cellsOk z top P k l u cells = true ∧ pairOk cells cells = true

end Erdos151.Order67.Master.H37Mixed
