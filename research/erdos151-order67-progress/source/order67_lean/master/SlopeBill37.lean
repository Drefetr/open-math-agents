import order67_lean.master.Spend37

/-! Simultaneous incidence, private-contact and comparison prices for
a closed interval of widths and internal excesses at 37 highs. -/
namespace Erdos151.Order67.Master.Spend37.Sloped
open Reduction Exterior41 LowerPrices Lower33 PurePrices

abbrev Cell := Spend34.Sloped.Cell
abbrev Rate := Spend34.Sloped.Rate
abbrev edge := Spend34.Sloped.edge
abbrev cost := Spend34.Sloped.cost

def feeAt (hit miss d r : Nat) : Int :=
  let special := miss = 5 ∧ r = 2
  let miss := if special then 1 else (min miss 4)-r
  let base := 4*(ComparisonFloors.val Selection32.reduced12 (66-d) : Int)
  if hit ≤ r then base else min base
    (4*(ComparisonFloors.val Selection32.reduced12 (66-d-miss) : Int) + (if special then 16 else 18)*(miss:Int))

def RootAt (G : Host) (hit miss : Nat) : Prop :=
  ∀ x, high G x → feeAt hit miss (degree G x) (Selection.r G x) +
    2*neighbours (Selection.bareNet G)
      (fun y => (degree G y : Int) + Reduction.bareDegree G y) x ≤ Selection.width G

def PlainBound (G : Host) (hit : Nat) : Prop :=
  ∀ x, high G x → hit ≤ Selection.r G x → ∀ u v a b : Int, v ≤ u → 0 ≤ v →
    supports (66-degree G x) u a → supports (66-degree G x) v b →
    2*(30-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-(30-(Selection.r G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(540-exc (J G) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)

def allowed (hit : Nat) (s : Row) (i : Rate) : Prop :=
  6 ≤ s.b ∧ hit ≤ s.b-s.t ∧ i.v ≤ i.u ∧ 0 ≤ i.v ∧
    supports (66-s.d) i.u i.a ∧ supports (66-s.d) i.v i.b

instance (hit : Nat) (s : Row) (i : Rate) : Decidable (allowed hit s i) := by unfold allowed; infer_instance

def vertex (e w : Int) (s : Row) (i : Rate) : Int :=
  let a := 30-((s.b-s.t:Nat):Int)
  (i.price:Int) * (i.v*w+(i.u-i.v)*(540-e)-2*a*i.a-2*(66-(s.d:Int)-a)*i.b)

def value (hit miss : Nat) (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (u - feeAt hit miss s.d (s.b-s.t)) +
  (s.clip : Int) * (4 * (36-(s.t:Int)) - floor s.b s.t) +
  (s.priv.map (fun i => (i.price : Int) * privateV 37 s.index i)).sum

def checkOne (P : Prices) (q : Nat) (g : Int) (β : Nat) (e w : Int) (hit miss : Nat) (s : Cell) : Bool :=
  let r := s.base
  decide (6 ≤ r.b → β ≤ r.root) &&
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.rates.all fun i => decide (allowed hit r i)) &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int))) +
    g*((r.d:Int)+r.b) + value hit miss w r + (s.rates.map (vertex e w r)).sum ≤ 0)

def valid (P : Prices) (cells : List Cell) (q : Nat) (g : Int) (β : Nat) (e ehi lo w : Int) (hit miss : Nat) : Bool :=
  decide (0 < 30*P.a + 37*P.h + min (P.m*(240+e)) (P.m*(240+ehi)) +
    min (((P.w:Int)+g)*lo + 37*((β:Int)*(w-lo))) (((P.w:Int)+g)*w) + (q:Int)*e) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne P q g β e w hit miss) &&
  cells.all (fun s => cells.all (fun t => decide (cost s t + cost t s ≤ 0)))

def Accepts (e ehi lo w : Int) (hit miss : Nat) : Prop :=
  ∃ P cells q g β, valid P cells q g β e ehi lo w hit miss = true

end Erdos151.Order67.Master.Spend37.Sloped
