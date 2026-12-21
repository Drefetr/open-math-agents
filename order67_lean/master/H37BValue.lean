import order67_lean.master.SlopeBill37

/-! Active vertices are exactly the lows in the pure case. Add a
price on ordered bare incidences within this class. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.BarePrice
open Reduction Exterior41 LowerPrices Lower33 PurePrices

def checkOne (P : Prices) (ρ q : Nat) (g : Int) (β : Nat) (e w : Int) (hit miss : Nat) (s : Cell) : Bool :=
  let r := s.base
  decide (6 ≤ r.b → β ≤ r.root) &&
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.rates.all fun i => decide (allowed hit r i)) &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (ρ:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value hit miss w r + (s.rates.map (vertex e w r)).sum ≤ 0)

def valid (P : Prices) (cells : List Cell) (ρ q : Nat) (g : Int) (β : Nat) (e cap lo w : Int) (hit miss : Nat) : Bool :=
  decide (0 < 30*P.a + 37*P.h + P.m*(240+e) + (ρ:Int)*cap +
    min (((P.w:Int)+g)*lo + 37*((β:Int)*(w-lo))) (((P.w:Int)+g)*w) + (q:Int)*e) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne P ρ q g β e w hit miss) &&
  cells.all (fun s => cells.all (fun t => decide (cost s t + cost t s ≤ 0)))

def Accepts (e cap lo w : Int) (hit miss : Nat) : Prop :=
  ∃ P cells ρ q g β, valid P cells ρ q g β e cap lo w hit miss = true

end Erdos151.Order67.Master.Spend37.Sloped.BarePrice
