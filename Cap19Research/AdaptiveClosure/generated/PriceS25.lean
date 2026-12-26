import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row25K0 : ValidSelect select → GoodRow 25 0 :=
  row_of_check select 0x2fbefbefbefbefbefbefbefbefbe492492475d75d75d492 25 0 (by decide) (by decide) (by decide +kernel)
private theorem row25K1 : ValidSelect select → GoodRow 25 1 :=
  row_of_check select 0x2fbefbefbefbefbefbefbefbefbe492492475d75d75d492 25 1 (by decide) (by decide) (by decide +kernel)
private theorem row25K2 : ValidSelect select → GoodRow 25 2 :=
  row_of_check select 0x2fbefbefbefbefbefbefbefbefbe492491d75d75d75d492 25 2 (by decide) (by decide) (by decide +kernel)
private theorem row25K3 : ValidSelect select → GoodRow 25 3 :=
  row_of_check select 0x134d3befbefbefbefbefbefbefbda6a491d75d75d75d752 25 3 (by decide) (by decide) (by decide +kernel)
private theorem row25K4 : ValidSelect select → GoodRow 25 4 :=
  row_of_check select 0x134d34d34efbefbefbefbefbef69a69d91d75d75d75d752 25 4 (by decide) (by decide) (by decide +kernel)
private theorem row25K5 : ValidSelect select → GoodRow 25 5 :=
  row_of_check select 0x134d34d34d34d8befbefbefbefebae9d75d75d75d75d752 25 5 (by decide) (by decide) (by decide +kernel)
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

end Erdos151.PriceCheck.Replay
