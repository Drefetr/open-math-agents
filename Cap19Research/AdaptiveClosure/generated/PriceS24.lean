import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row24K0 : ValidSelect select → GoodRow 24 0 :=
  row_of_check select 0x2baebaebaebaebaebbefbefbefbe492492475d75d75d492 24 0 (by decide) (by decide) (by decide +kernel)
private theorem row24K1 : ValidSelect select → GoodRow 24 1 :=
  row_of_check select 0x2baebaebaebaebaebbefbefbefbe492491d75d75d75d492 24 1 (by decide) (by decide) (by decide +kernel)
private theorem row24K2 : ValidSelect select → GoodRow 24 2 :=
  row_of_check select 0x2fbefbefbefbefbefbefbefbefbe492491d75d75d75d492 24 2 (by decide) (by decide) (by decide +kernel)
private theorem row24K3 : ValidSelect select → GoodRow 24 3 :=
  row_of_check select 0x134d34efbefbefbefbefbefbefbda6a491d75d75d75d752 24 3 (by decide) (by decide) (by decide +kernel)
private theorem row24K4 : ValidSelect select → GoodRow 24 4 :=
  row_of_check select 0x134d34d34d3befbefbefbefbef55a69d75d75d75d75d752 24 4 (by decide) (by decide) (by decide +kernel)
theorem support24 : ∀ k, 0 ≤ k → k ≤ 4 → ValidSelect select → GoodRow 24 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 24 k)) (l := 0) (u := 4) row24K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 24 k)) (l := 1) (u := 4) row24K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 24 k)) (l := 2) (u := 4) row24K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 24 k)) (l := 3) (u := 4) row24K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 24 k)) (l := 4) (u := 4) row24K4 ?_
  intro i h₁ h₂
  omega
#print axioms support24

end Erdos151.PriceCheck.Replay
