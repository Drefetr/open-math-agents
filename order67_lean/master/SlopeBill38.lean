import order67_lean.master.Spend38

/-! Simultaneous incidence, private-contact and comparison prices for
a closed interval of widths and internal excesses at the final two support sizes. -/
namespace Erdos151.Order67.Master.Spend38.Sloped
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
    2*((supportSize G:Int)-(Selection.r G x:Int))*a + 2*((66-(degree G x:Int))-((supportSize G:Int)-(Selection.r G x:Int)))*b ≤
      v*(Selection.width G - 2*neighbours (Selection.bareNet G)
        (fun y => (degree G y:Int)+Reduction.bareDegree G y) x) +
      (u-v)*(18*(supportSize G:Int)-exc (J G) - 2*neighbours (Selection.bareNet G)
        (fun y => (Selection.r G y:Int) + (if 6 ≤ Reduction.bareDegree G y then 0 else (degree G y:Int))) x)

def allowed (hit : Nat) (s : Row) (i : Rate) : Prop :=
  6 ≤ s.b ∧ hit ≤ s.b-s.t ∧ i.v ≤ i.u ∧ 0 ≤ i.v ∧
    supports (66-s.d) i.u i.a ∧ supports (66-s.d) i.v i.b

instance (hit : Nat) (s : Row) (i : Rate) : Decidable (allowed hit s i) := by unfold allowed; infer_instance

def vertex (n : Nat) (e w : Int) (s : Row) (i : Rate) : Int :=
  let a := (n:Int)-((s.b-s.t:Nat):Int)
  (i.price:Int) * (i.v*w+(i.u-i.v)*(18*(n:Int)-e)-2*a*i.a-2*(66-(s.d:Int)-a)*i.b)

def value (m hit miss : Nat) (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (u - feeAt hit miss s.d (s.b-s.t)) +
  (s.clip : Int) * (4 * ((m:Int)-s.t-1) - floor s.b s.t) +
  (s.priv.map (fun i => (i.price : Int) * privateV m s.index i)).sum

end Erdos151.Order67.Master.Spend38.Sloped
