import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row29K0 : ValidSelect select → GoodRow 29 0 :=
  row_of_check select 0x18618618618618618befbda69a6a4924924924924924492 29 0 (by decide) (by decide) (by decide +kernel)
private theorem row29K1 : ValidSelect select → GoodRow 29 1 :=
  row_of_check select 0x18618618618618618befbda69a6a4924924924924924492 29 1 (by decide) (by decide) (by decide +kernel)
private theorem row29K2 : ValidSelect select → GoodRow 29 2 :=
  row_of_check select 0x18618618618618618618bef69a6a492492492475d75d492 29 2 (by decide) (by decide) (by decide +kernel)
private theorem row29K3 : ValidSelect select → GoodRow 29 3 :=
  row_of_check select 0x18618618618618618618befd9a6a46a492475d75d75d492 29 3 (by decide) (by decide) (by decide +kernel)
private theorem row29K4 : ValidSelect select → GoodRow 29 4 :=
  row_of_check select 0x134d3618618618618618befd9a69a6a492475d75d75d492 29 4 (by decide) (by decide) (by decide +kernel)
private theorem row29K5 : ValidSelect select → GoodRow 29 5 :=
  row_of_check select 0x134d34d3618618618618befdb669a6a491d75d75d75d752 29 5 (by decide) (by decide) (by decide +kernel)
private theorem row29K6 : ValidSelect select → GoodRow 29 6 :=
  row_of_check select 0x134d34d34d3618618618db6db669a6a491d75d75d75d752 29 6 (by decide) (by decide) (by decide +kernel)
private theorem row29K7 : ValidSelect select → GoodRow 29 7 :=
  row_of_check select 0x134d34d34d34d8618618db6db669a6a491d75d75d75d752 29 7 (by decide) (by decide) (by decide +kernel)
private theorem row29K8 : ValidSelect select → GoodRow 29 8 :=
  row_of_check select 0x134d34d34d34d3618db6db6db6ebaeba75d75d75d75d75d 29 8 (by decide) (by decide) (by decide +kernel)
private theorem row29K9 : ValidSelect select → GoodRow 29 9 :=
  row_of_check select 0x134d34d34d34d34d8636db6dbaebaeba75d75d75d75d75d 29 9 (by decide) (by decide) (by decide +kernel)
theorem support29 : ∀ k, 0 ≤ k → k ≤ 9 → ValidSelect select → GoodRow 29 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 0) (u := 9) row29K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 1) (u := 9) row29K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 2) (u := 9) row29K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 3) (u := 9) row29K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 4) (u := 9) row29K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 5) (u := 9) row29K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 6) (u := 9) row29K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 7) (u := 9) row29K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 8) (u := 9) row29K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 9) (u := 9) row29K9 ?_
  intro i h₁ h₂
  omega
#print axioms support29

end Erdos151.PriceCheck.Replay
