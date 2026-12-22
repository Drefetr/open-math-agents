import order67_lean.master.PureBill34

/-! At each active vertex charge its contribution to the total debt.
The coefficient of marked incidence can be zero in this comparison. -/
namespace Erdos151.Order67.Master.Spend34
open PurePrices

def shift23 (p : Prices) (rate : Nat) (s : Row) : Prices :=
  { p with a := p.a + (rate : Int)*(5 - (s.b : Int)) }

def valid23 (p : Prices) (rate : Nat) (l u : Int) : Bool :=
  decide (p.m = 0 ∧ 0 < 33*p.a + 34*p.h + 23*(rate : Int) + (p.w:Int)*l) &&
  (p.rows.map Row.tag == tags) &&
  p.rows.all (fun s => checkRow (shift23 p rate s) false u s) &&
  p.rows.all (fun s => p.rows.all (fun t => decide (charge s t + charge t s ≤ 0)))

def Accepts23 (l u : Int) : Prop := ∃ p rate, valid23 p rate l u = true

end Erdos151.Order67.Master.Spend34
