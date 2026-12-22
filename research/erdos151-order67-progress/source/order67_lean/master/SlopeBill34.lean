import order67_lean.master.PureBill34

/-! Each of two slopes supplies a lower bound on the second deletion
charge. The first applies to active survivors, the second to the others. -/
namespace Erdos151.Order67.Master.Spend34
open private reduced11 from order67_lean.selection32.ReducedFloors

def supports (n : Nat) (u a : Int) : Prop :=
  (List.range 13).all (fun i => decide (a ≤ ComparisonFloors.charge reduced11 n i +
    u*(i:Int))) = true

instance (n : Nat) (u a : Int) : Decidable (supports n u a) := by
  unfold supports; infer_instance

namespace Sloped
open PurePrices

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
  6 ≤ s.b ∧ s.t < s.b ∧ i.v ≤ i.u ∧ 0 ≤ i.v ∧
    supports (66-s.d) i.u i.a ∧ supports (66-s.d) i.v i.b

instance (s : Row) (i : Rate) : Decidable (allowed s i) := by unfold allowed; infer_instance

def vertex (e w : Int) (s : Row) (i : Rate) : Int :=
  let a := 33-((s.b-s.t:Nat):Int)
  (i.price:Int) * (i.v*w+(i.u-i.v)*(594-e)-2*a*i.a-2*(66-(s.d:Int)-a)*i.b)

def edge (t : Row) (i : Rate) : Int :=
  (i.price:Int) * (-(2*i.v*((t.d:Int)+t.b)) -
    2*(i.u-i.v)*(((t.b-t.t:Nat):Int) + if 6 ≤ t.b then 0 else (t.d:Int)))

def shift (p : Prices) (k : Int) : Prices :=
  {p with a := p.a+k, h := p.h+k}

def cost (s t : Cell) : Int := charge s.base t.base + (s.rates.map (edge t.base)).sum

def checkOne (p : Prices) (e w : Int) (s : Cell) : Bool :=
  (s.rates.all fun i => decide (allowed s.base i)) &&
    checkRow (shift p (s.rates.map (vertex e w s.base)).sum) false w s.base

def valid (p : Prices) (cells : List Cell) (e l w : Int) : Bool :=
  decide (0 < 33*p.a + 34*p.h + p.m * (264+e) + (p.w:Int)*l) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne p e w) &&
  cells.all (fun s => cells.all (fun t => decide (cost s t + cost t s ≤ 0)))

def Accepts (e l w : Int) : Prop := ∃ p cells, valid p cells e l w = true

end Sloped
end Erdos151.Order67.Master.Spend34
