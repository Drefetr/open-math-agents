import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row21K0 : ValidSelect select → GoodRow 21 0 :=
  row_of_check select 0x104104104104104104104104104105d75d752492492492492492492 21 0 (by decide) (by decide) (by decide +kernel)
private theorem row21K1 : ValidSelect select → GoodRow 21 1 :=
  row_of_check select 0x104104104104104104104104105d75d75d752492492492492492492 21 1 (by decide) (by decide) (by decide +kernel)
theorem support21 : ∀ k, 0 ≤ k → k ≤ 1 → ValidSelect select → GoodRow 21 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 21 k)) (l := 0) (u := 1) row21K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 21 k)) (l := 1) (u := 1) row21K1 ?_
  intro i h₁ h₂
  omega
#print axioms support21

end Erdos151.Cap21.Replay
