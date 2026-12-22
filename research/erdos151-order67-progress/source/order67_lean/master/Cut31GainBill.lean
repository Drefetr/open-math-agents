import order67_lean.master.Cut31Bill

/-! The five-cut comparison charges every active incidence at a mixed
neighbour. A missing spoke at that mixed vertex is paid for by trimming. -/
namespace Erdos151.Order67.Master.Cut31
open Reduction Exterior41 Lower33 LowerPrices
namespace Gain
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
  6 ≤ s.b ∧ s.d = s.b ∧ s.t < s.b ∧ i.v ≤ i.u ∧ 5*(i.u-i.v) ≤ 2*i.v ∧ 0 ≤ i.v ∧
    supports (66-s.d) i.u i.a ∧ supports (66-s.d) i.v i.b

instance (s : Row) (i : Rate) : Decidable (allowed s i) := by unfold allowed; infer_instance

def vertex (M : Int) (w : Int) (s : Row) (i : Rate) : Int :=
  let a := 31-((s.b-s.t:Nat):Int)
  (i.price:Int) * (i.v*w+(i.u-i.v)*((806-M))-2*a*i.a-2*(66-(s.d:Int)-a)*i.b)

def edge (t : Row) (i : Rate) : Int :=
  (i.price:Int) * (-(2*i.v*((t.d:Int)+t.b)) -
    (i.u-i.v)*(2*((t.b-t.t:Nat):Int) + if 6 ≤ t.b then (t.d:Int)-t.b else 2*(t.d:Int)))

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

def tilt (P : Prices) (k w : Int) : Prices := {P with h := P.h + k*w}

def pos (M : Int) (P : Prices) (k w : Int) : Int :=
  31*P.a + 35*(P.h+k*w) + P.mx + P.m * M + (P.w:Int)*w

def cellsOk (M : Int) (P : Prices) (k l u : Int) (cells : List Cell) : Bool :=
  decide (0 < pos M P k l ∧ 0 < pos M P k u) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne M (tilt P k l) l) &&
  cells.all (checkOne M (tilt P k u) u)

def pairOk (a b : List Cell) : Bool :=
  a.all (fun s => b.all (fun t => decide (cost s t + cost t s ≤ 0)))

theorem pair_append {a b : List Cell} (aa : pairOk a a = true)
    (ab : pairOk a b = true) (bb : pairOk b b = true) :
    pairOk (a ++ b) (a ++ b) = true := by
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq,List.mem_append] at *
  rintro i (ia|ib) j (ja|jb)
  · exact aa _ ia _ ja
  · exact ab _ ia _ jb
  · rw [Int.add_comm]
    exact ab _ ja _ ib
  exact bb _ ib _ jb

def Band (M : Int) (l u : Int) : Prop :=
  ∃ (P : Prices) (k : Int) (cells : List Cell),
    cellsOk M P k l u cells = true ∧ pairOk cells cells = true

end Gain
end Erdos151.Order67.Master.Cut31
