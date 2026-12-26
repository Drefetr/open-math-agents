import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row20K0 : ValidSelect select → GoodRow 20 0 :=
  row_of_check select 0xf1e3c78f1e3c78f1e3c78f1e3c78f1e3ce1c3870e1c3870e1c3870e1c38 20 0 (by decide) (by decide) (by decide +kernel)
theorem support20 : ∀ k, 0 ≤ k → k ≤ 0 → ValidSelect select → GoodRow 20 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 20 k)) (l := 0) (u := 0) row20K0 ?_
  intro i h₁ h₂
  omega
#print axioms support20

end Erdos151.Cap20.Replay
