import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row30K0 : ValidSelect select → GoodRow 30 0 :=
  row_of_check select 0x18618618618618618618bda69a6a4924924924924924492 30 0 (by decide) (by decide) (by decide +kernel)
private theorem row30K1 : ValidSelect select → GoodRow 30 1 :=
  row_of_check select 0x18618618618618618618bda69a6a4924924924924924492 30 1 (by decide) (by decide) (by decide +kernel)
private theorem row30K2 : ValidSelect select → GoodRow 30 2 :=
  row_of_check select 0x18618618618618618618bef69a6a4924924924924cd2492 30 2 (by decide) (by decide) (by decide +kernel)
private theorem row30K3 : ValidSelect select → GoodRow 30 3 :=
  row_of_check select 0x18618618618618618618befd9a6a46a492491d75d75d492 30 3 (by decide) (by decide) (by decide +kernel)
private theorem row30K4 : ValidSelect select → GoodRow 30 4 :=
  row_of_check select 0x18618618618618618618befd9a69a6a492475d75d75d492 30 4 (by decide) (by decide) (by decide +kernel)
private theorem row30K5 : ValidSelect select → GoodRow 30 5 :=
  row_of_check select 0x134d34d3618618618618db6db669a6a492475d75d75d752 30 5 (by decide) (by decide) (by decide +kernel)
private theorem row30K6 : ValidSelect select → GoodRow 30 6 :=
  row_of_check select 0x134d34d34d8618618618db6db669a6a491d75d75d75d752 30 6 (by decide) (by decide) (by decide +kernel)
private theorem row30K7 : ValidSelect select → GoodRow 30 7 :=
  row_of_check select 0x134d34d34d34d8618618db6db669a6a491d75d75d75d752 30 7 (by decide) (by decide) (by decide +kernel)
private theorem row30K8 : ValidSelect select → GoodRow 30 8 :=
  row_of_check select 0x134d34d34d34d3618636db6db6ebae9d91d75d75d75d752 30 8 (by decide) (by decide) (by decide +kernel)
private theorem row30K9 : ValidSelect select → GoodRow 30 9 :=
  row_of_check select 0x134d34d34d34d34d8636db6db6ebaeba75d75d75d75d75d 30 9 (by decide) (by decide) (by decide +kernel)
private theorem row30K10 : ValidSelect select → GoodRow 30 10 :=
  row_of_check select 0x134d34d34d34d34d8db6db6dbaebaebae9d75d75d75d75d 30 10 (by decide) (by decide) (by decide +kernel)
theorem support30 : ∀ k, 0 ≤ k → k ≤ 10 → ValidSelect select → GoodRow 30 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 0) (u := 10) row30K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 1) (u := 10) row30K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 2) (u := 10) row30K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 3) (u := 10) row30K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 4) (u := 10) row30K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 5) (u := 10) row30K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 6) (u := 10) row30K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 7) (u := 10) row30K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 8) (u := 10) row30K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 9) (u := 10) row30K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 30 k)) (l := 10) (u := 10) row30K10 ?_
  intro i h₁ h₂
  omega
#print axioms support30

end Erdos151.PriceCheck.Replay
