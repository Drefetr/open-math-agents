import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row23K0 : ValidSelect select → GoodRow 23 0 :=
  row_of_check select 0x2baebaebaebaebaebaebaebaebaebae491d75d75d75d492 23 0 (by decide) (by decide) (by decide +kernel)
private theorem row23K1 : ValidSelect select → GoodRow 23 1 :=
  row_of_check select 0x2baebaebaebaebaebaebaebaebaebae491d75d75d75d492 23 1 (by decide) (by decide) (by decide +kernel)
private theorem row23K2 : ValidSelect select → GoodRow 23 2 :=
  row_of_check select 0x2baebaebaebaebaebaefbefbefbef6a491d75d75d75d492 23 2 (by decide) (by decide) (by decide +kernel)
private theorem row23K3 : ValidSelect select → GoodRow 23 3 :=
  row_of_check select 0x134d34d3aebaebaebbefbefbefbef69d75d75d75d75d752 23 3 (by decide) (by decide) (by decide +kernel)
theorem support23 : ∀ k, 0 ≤ k → k ≤ 3 → ValidSelect select → GoodRow 23 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 23 k)) (l := 0) (u := 3) row23K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 23 k)) (l := 1) (u := 3) row23K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 23 k)) (l := 2) (u := 3) row23K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 23 k)) (l := 3) (u := 3) row23K3 ?_
  intro i h₁ h₂
  omega
#print axioms support23

end Erdos151.PriceCheck.Replay
