import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row25K0 : ValidSelect select → GoodRow 25 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3ce1c3870e1c3870e1c38 25 0 (by decide) (by decide) (by decide +kernel)
private theorem row25K1 : ValidSelect select → GoodRow 25 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3ce1c3870e1c3870e1c38 25 1 (by decide) (by decide) (by decide +kernel)
private theorem row25K2 : ValidSelect select → GoodRow 25 2 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e4ce1c3870e1c3870e1c38 25 2 (by decide) (by decide) (by decide +kernel)
private theorem row25K3 : ValidSelect select → GoodRow 25 3 :=
  row_of_check select 0xa142850f1e3c78f1e3c78f1e3c78f1e3c78f3870e1c3870e1c3870e1c38 25 3 (by decide) (by decide) (by decide +kernel)
private theorem row25K4 : ValidSelect select → GoodRow 25 4 :=
  row_of_check select 0xa142850a142850f1e3c78f1e3c78f1e3c78f3870e1c3870e1c3870e1c38 25 4 (by decide) (by decide) (by decide +kernel)
private theorem row25K5 : ValidSelect select → GoodRow 25 5 :=
  row_of_check select 0xa142850a142850a143c78f1e3c78f1e3c78d3870e1c3870e1c3870e1c38 25 5 (by decide) (by decide) (by decide +kernel)
theorem support25 : ∀ k, 0 ≤ k → k ≤ 5 → ValidSelect select → GoodRow 25 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 25 k)) (l := 0) (u := 5) row25K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 25 k)) (l := 1) (u := 5) row25K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 25 k)) (l := 2) (u := 5) row25K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 25 k)) (l := 3) (u := 5) row25K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 25 k)) (l := 4) (u := 5) row25K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 25 k)) (l := 5) (u := 5) row25K5 ?_
  intro i h₁ h₂
  omega
#print axioms support25

end Erdos151.Cap20.Replay
