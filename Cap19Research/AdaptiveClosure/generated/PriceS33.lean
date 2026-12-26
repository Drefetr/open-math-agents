import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row33K0 : ValidSelect select → GoodRow 33 0 :=
  row_of_check select 0x18618618618618baebaebaebbbee4924924924924924492 33 0 (by decide) (by decide) (by decide +kernel)
private theorem row33K1 : ValidSelect select → GoodRow 33 1 :=
  row_of_check select 0x18618618618618618618bae6bbee4924924924924924492 33 1 (by decide) (by decide) (by decide +kernel)
private theorem row33K2 : ValidSelect select → GoodRow 33 2 :=
  row_of_check select 0x18618618618618618618bae69a6a4924924924924912492 33 2 (by decide) (by decide) (by decide +kernel)
private theorem row33K3 : ValidSelect select → GoodRow 33 3 :=
  row_of_check select 0x18618618618618618618db6d9a6a46a4924924924924492 33 3 (by decide) (by decide) (by decide +kernel)
private theorem row33K4 : ValidSelect select → GoodRow 33 4 :=
  row_of_check select 0x18618618618618618618db6db669a6a4924924924cf3492 33 4 (by decide) (by decide) (by decide +kernel)
private theorem row33K5 : ValidSelect select → GoodRow 33 5 :=
  row_of_check select 0x18618618618618618618db6db669a6a4924924933cf3492 33 5 (by decide) (by decide) (by decide +kernel)
private theorem row33K6 : ValidSelect select → GoodRow 33 6 :=
  row_of_check select 0x134d3618618618618618db6db669a6a4924924cf3cf3492 33 6 (by decide) (by decide) (by decide +kernel)
private theorem row33K7 : ValidSelect select → GoodRow 33 7 :=
  row_of_check select 0x134d34d3618618618618db6db669a6a4924924cf3cf3492 33 7 (by decide) (by decide) (by decide +kernel)
private theorem row33K8 : ValidSelect select → GoodRow 33 8 :=
  row_of_check select 0x134d34d34d8618618618db6db6d9a6a492491dcf3cf3492 33 8 (by decide) (by decide) (by decide +kernel)
private theorem row33K9 : ValidSelect select → GoodRow 33 9 :=
  row_of_check select 0x134d34d34d3618618618db6db6d9a6a492475dcf3cf3492 33 9 (by decide) (by decide) (by decide +kernel)
private theorem row33K10 : ValidSelect select → GoodRow 33 10 :=
  row_of_check select 0x134d34d34d34d8618636db6db6db669a92475dcf3cf3492 33 10 (by decide) (by decide) (by decide +kernel)
private theorem row33K11 : ValidSelect select → GoodRow 33 11 :=
  row_of_check select 0x134d34d34d34d3618db6db6db6db669aa6475d75d75d492 33 11 (by decide) (by decide) (by decide +kernel)
private theorem row33K12 : ValidSelect select → GoodRow 33 12 :=
  row_of_check select 0x134d34d34d34d34d8636db6db6555ebaa6475d75d75d412 33 12 (by decide) (by decide) (by decide +kernel)
private theorem row33K13 : ValidSelect select → GoodRow 33 13 :=
  row_of_check select 0x134d34d34d34d34d8636db6db6555ebaa5d75d75d75d410 33 13 (by decide) (by decide) (by decide +kernel)
theorem support33 : ∀ k, 0 ≤ k → k ≤ 13 → ValidSelect select → GoodRow 33 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 0) (u := 13) row33K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 1) (u := 13) row33K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 2) (u := 13) row33K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 3) (u := 13) row33K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 4) (u := 13) row33K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 5) (u := 13) row33K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 6) (u := 13) row33K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 7) (u := 13) row33K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 8) (u := 13) row33K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 9) (u := 13) row33K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 10) (u := 13) row33K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 11) (u := 13) row33K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 12) (u := 13) row33K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 33 k)) (l := 13) (u := 13) row33K13 ?_
  intro i h₁ h₂
  omega
#print axioms support33

end Erdos151.PriceCheck.Replay
