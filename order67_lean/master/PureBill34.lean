import order67_lean.master.PureBill

/-! Bare edge rates and deletion charges are the same as at 33 highs.
Change the two population counts in the initial balance and use 34 as
the number of highs in the clipped and private contact bounds. -/
namespace Erdos151.Order67.Master.Spend34
open Reduction Exterior41 LowerPrices Lower33 PurePrices

def value (g : Bool) (u : Int) (s : Row) : Int :=
  (s.t : Int) * s.highRate + ((s.b : Int)-s.t) * s.lowRate +
  (s.root : Int) * (u - fee g s.d (s.b-s.t)) +
  (s.clip : Int) * (4 * (33-(s.t:Int)) - floor s.b s.t) +
  (s.priv.map (fun i => (i.price : Int) * privateV 34 s.index i)).sum

def checkRow (p : Prices) (g : Bool) (u : Int) (s : Row) : Bool :=
  decide (s.root = 0 ∨ 6 ≤ s.b) &&
  decide (s.clip = 0 ∨ 10 ≤ s.b ∧ s.b ≤ 13) &&
  s.priv.all (allowed s.index) &&
  decide (term p s + value g u s ≤ 0)

def valid (p : Prices) (e : Int) (g : Bool) (l u : Int) : Bool :=
  decide (0 < 33*p.a + 34*p.h + p.m * (264+e) + (p.w:Int)*l) &&
  (p.rows.map Row.tag == tags) &&
  p.rows.all (checkRow p g u) &&
  p.rows.all (fun s => p.rows.all (fun t => decide (charge s t + charge t s ≤ 0)))

def Accepts (e : Int) (g : Bool) (l u : Int) : Prop := ∃ p, valid p e g l u = true

end Erdos151.Order67.Master.Spend34
