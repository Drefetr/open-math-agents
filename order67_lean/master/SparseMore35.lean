import order67_lean.master.BusySparse35

/-! Precharge three vertices with at most two high contacts. -/
namespace Erdos151.Order67.Master.Spend35.Sloped.Busy
open PurePrices

def raise (b : Book) (j : Nat) : Book := {b with z2 := b.z2+j}

def priceChecks (b : Book) (P : Prices) (cells : List Cell) (q : Nat) (g w margin : Int) : Bool :=
  decide (0 < 32*P.a + 35*P.h + P.m*(256+22) + ((P.w:Int)+g)*w + (q:Int)*22 + margin) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne b P q g 22 w) &&
  cells.all (fun s => cells.all (fun t => decide (arc b s t + arc b t s ≤ 0)))

def ExtraAccepts (w : Int) : Prop :=
  ∃ b j P cells q g, SparseGood 1 b ∧ priceChecks (raise b j) P cells q g w (105*(j:Int)) = true

end Erdos151.Order67.Master.Spend35.Sloped.Busy
