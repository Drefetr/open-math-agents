import order67_lean.master.PureBill34

/-! A price may charge the marked incidence and the active debt simultaneously.
Keep the resulting inequality, so one price can apply at all widths. -/
namespace Erdos151.Order67.Master.Spend34
open PurePrices

def shiftDebt (p : Prices) (q : Nat) (s : Row) : Prices :=
  { p with a := p.a + (q : Int) * (5 - (s.b : Int)) }

def checkDebt (p : Prices) (q : Nat) (u : Int) : Bool :=
  (p.rows.map Row.tag == tags) &&
  p.rows.all (fun s => checkRow (shiftDebt p q s) false u s) &&
  p.rows.all (fun s => p.rows.all (fun t => decide (charge s t + charge t s ≤ 0)))

def DebtPrice (u : Int) (q : Nat) (a h m : Int) (w : Nat) : Prop :=
  ∃ rows, checkDebt ⟨a,h,m,w,rows⟩ q u = true

end Erdos151.Order67.Master.Spend34
