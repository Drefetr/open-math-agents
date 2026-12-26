import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row23K0 : ValidSelect select → GoodRow 23 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f1e3ce1c3870e1c3870e1c38 23 0 (by decide) (by decide) (by decide +kernel)
private theorem row23K1 : ValidSelect select → GoodRow 23 1 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3c78f3870e1c3870e1c3870e1c38 23 1 (by decide) (by decide) (by decide +kernel)
private theorem row23K2 : ValidSelect select → GoodRow 23 2 :=
  row_of_check select 0xa143c78f1e3c78f1e3c78f1e3c78f1e3c78f3870e1c3870e1c3870e1c38 23 2 (by decide) (by decide) (by decide +kernel)
private theorem row23K3 : ValidSelect select → GoodRow 23 3 :=
  row_of_check select 0xa142850a142878f1e3c78f1e3c78f1e3c78f3870e1c3870e1c3870e1c38 23 3 (by decide) (by decide) (by decide +kernel)
theorem support23 : ∀ k, 0 ≤ k → k ≤ 3 → ValidSelect select → GoodRow 23 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 23 k)) (l := 0) (u := 3) row23K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 23 k)) (l := 1) (u := 3) row23K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 23 k)) (l := 2) (u := 3) row23K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 23 k)) (l := 3) (u := 3) row23K3 ?_
  intro i h₁ h₂
  omega
#print axioms support23

end Erdos151.Cap20.Replay
