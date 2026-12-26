import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row28K0 : ValidSelect select → GoodRow 28 0 :=
  row_of_check select 0x18618618618618befbefbef69a6a4924924924924924492 28 0 (by decide) (by decide) (by decide +kernel)
private theorem row28K1 : ValidSelect select → GoodRow 28 1 :=
  row_of_check select 0x18618618618618befbefbef69a6a4924924924924cd2492 28 1 (by decide) (by decide) (by decide +kernel)
private theorem row28K2 : ValidSelect select → GoodRow 28 2 :=
  row_of_check select 0x18618618618618618befbefbda6a492492475d75d75d492 28 2 (by decide) (by decide) (by decide +kernel)
private theorem row28K3 : ValidSelect select → GoodRow 28 3 :=
  row_of_check select 0x18618618618618618befbefbda6a46a492475d75d75d492 28 3 (by decide) (by decide) (by decide +kernel)
private theorem row28K4 : ValidSelect select → GoodRow 28 4 :=
  row_of_check select 0x134d34d8618618618befbefd9a69a6a491d75d75d75d752 28 4 (by decide) (by decide) (by decide +kernel)
private theorem row28K5 : ValidSelect select → GoodRow 28 5 :=
  row_of_check select 0x134d34d34d8618618befbefdb669a6a491d75d75d75d752 28 5 (by decide) (by decide) (by decide +kernel)
private theorem row28K6 : ValidSelect select → GoodRow 28 6 :=
  row_of_check select 0x134d34d34d34d861862fbefdb669a6a491d75d75d75d752 28 6 (by decide) (by decide) (by decide +kernel)
private theorem row28K7 : ValidSelect select → GoodRow 28 7 :=
  row_of_check select 0x134d34d34d34d3618636db6db6ebae9d75d75d75d75d752 28 7 (by decide) (by decide) (by decide +kernel)
private theorem row28K8 : ValidSelect select → GoodRow 28 8 :=
  row_of_check select 0x134d34d34d34d34d8db6db6dbaebaeba75d75d75d75d75d 28 8 (by decide) (by decide) (by decide +kernel)
theorem support28 : ∀ k, 0 ≤ k → k ≤ 8 → ValidSelect select → GoodRow 28 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 0) (u := 8) row28K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 1) (u := 8) row28K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 2) (u := 8) row28K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 3) (u := 8) row28K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 4) (u := 8) row28K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 5) (u := 8) row28K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 6) (u := 8) row28K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 7) (u := 8) row28K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 28 k)) (l := 8) (u := 8) row28K8 ?_
  intro i h₁ h₂
  omega
#print axioms support28

end Erdos151.PriceCheck.Replay
