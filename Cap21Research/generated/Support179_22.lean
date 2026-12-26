import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row22K0 : ValidSelect select → GoodRow 22 0 :=
  row_of_check select 0x104104104104104104104104104104105d75d75249249249c712492 22 0 (by decide) (by decide) (by decide +kernel)
private theorem row22K1 : ValidSelect select → GoodRow 22 1 :=
  row_of_check select 0x104104104104104104104104104105d75d75d75249249249c712492 22 1 (by decide) (by decide) (by decide +kernel)
private theorem row22K2 : ValidSelect select → GoodRow 22 2 :=
  row_of_check select 0x104104104104104104104104105d75d75d75275249249249c712492 22 2 (by decide) (by decide) (by decide +kernel)
theorem support22 : ∀ k, 0 ≤ k → k ≤ 2 → ValidSelect select → GoodRow 22 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 22 k)) (l := 0) (u := 2) row22K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 22 k)) (l := 1) (u := 2) row22K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 22 k)) (l := 2) (u := 2) row22K2 ?_
  intro i h₁ h₂
  omega
#print axioms support22

end Erdos151.Cap21.Replay
