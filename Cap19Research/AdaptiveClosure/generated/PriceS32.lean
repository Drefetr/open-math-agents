import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row32K0 : ValidSelect select → GoodRow 32 0 :=
  row_of_check select 0x18618618618618baebaeb9a6bbee4924924924924924492 32 0 (by decide) (by decide) (by decide +kernel)
private theorem row32K1 : ValidSelect select → GoodRow 32 1 :=
  row_of_check select 0x18618618618618618618b9a69a6a4924924924924924492 32 1 (by decide) (by decide) (by decide +kernel)
private theorem row32K2 : ValidSelect select → GoodRow 32 2 :=
  row_of_check select 0x18618618618618618618bda69a6a4924924924924924492 32 2 (by decide) (by decide) (by decide +kernel)
private theorem row32K3 : ValidSelect select → GoodRow 32 3 :=
  row_of_check select 0x18618618618618618618befd9a6a46a4924924924e52492 32 3 (by decide) (by decide) (by decide +kernel)
private theorem row32K4 : ValidSelect select → GoodRow 32 4 :=
  row_of_check select 0x18618618618618618618db6db669a6a4924924939cf3492 32 4 (by decide) (by decide) (by decide +kernel)
private theorem row32K5 : ValidSelect select → GoodRow 32 5 :=
  row_of_check select 0x18618618618618618618db6db669a6a4924924cf3cf3492 32 5 (by decide) (by decide) (by decide +kernel)
private theorem row32K6 : ValidSelect select → GoodRow 32 6 :=
  row_of_check select 0x134d34d8618618618618db6db669a6a4924924cf3cf3492 32 6 (by decide) (by decide) (by decide +kernel)
private theorem row32K7 : ValidSelect select → GoodRow 32 7 :=
  row_of_check select 0x134d34d34d8618618618db6db669a6a492475d75d75d492 32 7 (by decide) (by decide) (by decide +kernel)
private theorem row32K8 : ValidSelect select → GoodRow 32 8 :=
  row_of_check select 0x134d34d34d3618618636db6db6d9a6a492475d75d75d752 32 8 (by decide) (by decide) (by decide +kernel)
private theorem row32K9 : ValidSelect select → GoodRow 32 9 :=
  row_of_check select 0x134d34d34d34d8618636db6db6d9a6a491d75d75d75d752 32 9 (by decide) (by decide) (by decide +kernel)
private theorem row32K10 : ValidSelect select → GoodRow 32 10 :=
  row_of_check select 0x134d34d34d34d3618636db6db6db6eba91d75d75d75d752 32 10 (by decide) (by decide) (by decide +kernel)
private theorem row32K11 : ValidSelect select → GoodRow 32 11 :=
  row_of_check select 0x134d34d34d34d34d8db6db6db6ebaebaa5d75d75d75d752 32 11 (by decide) (by decide) (by decide +kernel)
private theorem row32K12 : ValidSelect select → GoodRow 32 12 :=
  row_of_check select 0x134d34d34d34d34d8db6db6db6ebaebae9d75d75d75d410 32 12 (by decide) (by decide) (by decide +kernel)
theorem support32 : ∀ k, 0 ≤ k → k ≤ 12 → ValidSelect select → GoodRow 32 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 0) (u := 12) row32K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 1) (u := 12) row32K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 2) (u := 12) row32K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 3) (u := 12) row32K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 4) (u := 12) row32K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 5) (u := 12) row32K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 6) (u := 12) row32K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 7) (u := 12) row32K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 8) (u := 12) row32K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 9) (u := 12) row32K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 10) (u := 12) row32K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 11) (u := 12) row32K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 32 k)) (l := 12) (u := 12) row32K12 ?_
  intro i h₁ h₂
  omega
#print axioms support32

end Erdos151.PriceCheck.Replay
