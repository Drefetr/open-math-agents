import order67_lean.master.SlopeBill35

/-! At three active hits, all surviving witnesses have a common vertex.
Only the fee of the first comparison needs this distinction. -/
namespace Erdos151.Order67.Master.Spend35.Adaptive
open Reduction Exterior41 LowerPrices Lower33 PurePrices

def feeAt (hit miss d r : Nat) : Int :=
  Sloped.feeAt hit (if 3 ≤ r then 1 else miss) d r

def RootAt (G : Host) (hit miss : Nat) : Prop :=
  ∀ x, high G x → feeAt hit miss (degree G x) (Selection.r G x) +
    2*neighbours (Selection.bareNet G)
      (fun y => (degree G y : Int) + Reduction.bareDegree G y) x ≤ Selection.width G

def steps (miss : Nat) (s : Row) : Nat :=
  if 3 ≤ s.b-s.t then 1 else miss

def valid (P : Prices) (cells : List Sloped.Cell) (q : Nat) (g : Int) (β : Nat)
    (e ehi lo w : Int) (hit miss : Nat) : Bool :=
  decide (0 < 32*P.a + 35*P.h + min (P.m*(256+e)) (P.m*(256+ehi)) +
    min (((P.w:Int)+g)*lo + 35*((β:Int)*(w-lo))) (((P.w:Int)+g)*w) + (q:Int)*e) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (fun s => Sloped.checkOne P q g β e w hit (steps miss s.base) s) &&
  cells.all (fun s => cells.all (fun t => decide (Sloped.cost s t + Sloped.cost t s ≤ 0)))

def Accepts (e ehi lo w : Int) (hit miss : Nat) : Prop :=
  ∃ P cells q g β, valid P cells q g β e ehi lo w hit miss = true

end Erdos151.Order67.Master.Spend35.Adaptive
