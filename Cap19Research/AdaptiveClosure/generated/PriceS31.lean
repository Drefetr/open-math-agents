import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row31K0 : ValidSelect select → GoodRow 31 0 :=
  row_of_check select 0x18618618618618618618b9a69a6a4924924924924924492 31 0 (by decide) (by decide) (by decide +kernel)
private theorem row31K1 : ValidSelect select → GoodRow 31 1 :=
  row_of_check select 0x18618618618618618618bda69a6a4924924924924924492 31 1 (by decide) (by decide) (by decide +kernel)
private theorem row31K2 : ValidSelect select → GoodRow 31 2 :=
  row_of_check select 0x18618618618618618618bda69a6a4924924924924924492 31 2 (by decide) (by decide) (by decide +kernel)
private theorem row31K3 : ValidSelect select → GoodRow 31 3 :=
  row_of_check select 0x18618618618618618618befd9a6a46a492492492475d492 31 3 (by decide) (by decide) (by decide +kernel)
private theorem row31K4 : ValidSelect select → GoodRow 31 4 :=
  row_of_check select 0x18618618618618618618befd9a69a6a492475d75d75d492 31 4 (by decide) (by decide) (by decide +kernel)
private theorem row31K5 : ValidSelect select → GoodRow 31 5 :=
  row_of_check select 0x134d3618618618618618db6db669a6a492475d75d75d492 31 5 (by decide) (by decide) (by decide +kernel)
private theorem row31K6 : ValidSelect select → GoodRow 31 6 :=
  row_of_check select 0x134d34d3618618618618db6db669a6a492475d75d75d752 31 6 (by decide) (by decide) (by decide +kernel)
private theorem row31K7 : ValidSelect select → GoodRow 31 7 :=
  row_of_check select 0x134d34d34d3618618618db6db669a6a491d75d75d75d752 31 7 (by decide) (by decide) (by decide +kernel)
private theorem row31K8 : ValidSelect select → GoodRow 31 8 :=
  row_of_check select 0x134d34d34d34d8618636db6db6d9a6a491d75d75d75d752 31 8 (by decide) (by decide) (by decide +kernel)
private theorem row31K9 : ValidSelect select → GoodRow 31 9 :=
  row_of_check select 0x134d34d34d34d3618636db6db6ebaeba91d75d75d75d752 31 9 (by decide) (by decide) (by decide +kernel)
private theorem row31K10 : ValidSelect select → GoodRow 31 10 :=
  row_of_check select 0x134d34d34d34d34d8636db6db6ebaeba75d75d75d75d75d 31 10 (by decide) (by decide) (by decide +kernel)
private theorem row31K11 : ValidSelect select → GoodRow 31 11 :=
  row_of_check select 0x134d34d34d34d34d8db6db6dbaebaebae9d75d75d75d75d 31 11 (by decide) (by decide) (by decide +kernel)
theorem support31 : ∀ k, 0 ≤ k → k ≤ 11 → ValidSelect select → GoodRow 31 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 0) (u := 11) row31K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 1) (u := 11) row31K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 2) (u := 11) row31K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 3) (u := 11) row31K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 4) (u := 11) row31K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 5) (u := 11) row31K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 6) (u := 11) row31K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 7) (u := 11) row31K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 8) (u := 11) row31K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 9) (u := 11) row31K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 10) (u := 11) row31K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 31 k)) (l := 11) (u := 11) row31K11 ?_
  intro i h₁ h₂
  omega
#print axioms support31

end Erdos151.PriceCheck.Replay
