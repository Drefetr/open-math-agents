import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row27K0 : ValidSelect select → GoodRow 27 0 :=
  row_of_check select 0x18618618618618befbefbefbda6a4924924924924924492 27 0 (by decide) (by decide) (by decide +kernel)
private theorem row27K1 : ValidSelect select → GoodRow 27 1 :=
  row_of_check select 0x18618618618618befbefbefbda6a492492475d75d75d492 27 1 (by decide) (by decide) (by decide +kernel)
private theorem row27K2 : ValidSelect select → GoodRow 27 2 :=
  row_of_check select 0x18618618618618befbefbefbda6a492492475d75d75d492 27 2 (by decide) (by decide) (by decide +kernel)
private theorem row27K3 : ValidSelect select → GoodRow 27 3 :=
  row_of_check select 0x18618618618618befbefbefbef69a6a491d75d75d75d492 27 3 (by decide) (by decide) (by decide +kernel)
private theorem row27K4 : ValidSelect select → GoodRow 27 4 :=
  row_of_check select 0x134d34d3618618618befbefbef69a6a491d75d75d75d752 27 4 (by decide) (by decide) (by decide +kernel)
private theorem row27K5 : ValidSelect select → GoodRow 27 5 :=
  row_of_check select 0x134d34d34d3618618befbefdb669a6a491d75d75d75d752 27 5 (by decide) (by decide) (by decide +kernel)
private theorem row27K6 : ValidSelect select → GoodRow 27 6 :=
  row_of_check select 0x134d34d34d34d8618befbefdb669a69d91d75d75d75d752 27 6 (by decide) (by decide) (by decide +kernel)
private theorem row27K7 : ValidSelect select → GoodRow 27 7 :=
  row_of_check select 0x134d34d34d34d34d8befbefdbaebaeba75d75d75d75d75d 27 7 (by decide) (by decide) (by decide +kernel)
theorem support27 : ∀ k, 0 ≤ k → k ≤ 7 → ValidSelect select → GoodRow 27 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 0) (u := 7) row27K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 1) (u := 7) row27K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 2) (u := 7) row27K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 3) (u := 7) row27K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 4) (u := 7) row27K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 5) (u := 7) row27K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 6) (u := 7) row27K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 27 k)) (l := 7) (u := 7) row27K7 ?_
  intro i h₁ h₂
  omega
#print axioms support27

end Erdos151.PriceCheck.Replay
