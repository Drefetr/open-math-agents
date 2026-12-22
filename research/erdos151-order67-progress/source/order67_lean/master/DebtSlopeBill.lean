import order67_lean.master.DebtBill34
import order67_lean.master.SlopeBill34

/-! An additional debt multiplier in the second deletion price. -/
namespace Erdos151.Order67.Master.Spend34.Sloped
open PurePrices

def debtValid (p : Prices) (cells : List Cell) (q : Nat) (e l d : Int) : Bool :=
  decide (0 < 33*p.a + 34*p.h + p.m*(264+e) + (p.w:Int)*l + (q:Int)*d) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (fun s => checkOne (shiftDebt p q s.base) e l s) &&
  cells.all (fun s => cells.all (fun t => decide (cost s t + cost t s ≤ 0)))

def AtDebt (e w d : Int) : Prop := ∃ p cells q, debtValid p cells q e w d = true

end Erdos151.Order67.Master.Spend34.Sloped
