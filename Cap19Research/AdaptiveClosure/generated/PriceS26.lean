import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row26K0 : ValidSelect select → GoodRow 26 0 :=
  row_of_check select 0x2fbefbefbefbefbefbefbefbefbe492492475dcf3cd2492 26 0 (by decide) (by decide) (by decide +kernel)
private theorem row26K1 : ValidSelect select → GoodRow 26 1 :=
  row_of_check select 0x2fbefbefbefbefbefbefbefbefbe492492475d75d75d492 26 1 (by decide) (by decide) (by decide +kernel)
private theorem row26K2 : ValidSelect select → GoodRow 26 2 :=
  row_of_check select 0x2fbefbefbefbefbefbefbefbefbe492492475d75d75d492 26 2 (by decide) (by decide) (by decide +kernel)
private theorem row26K3 : ValidSelect select → GoodRow 26 3 :=
  row_of_check select 0x18618befbefbefbefbefbefbef69a6a491d75d75d75d752 26 3 (by decide) (by decide) (by decide +kernel)
private theorem row26K4 : ValidSelect select → GoodRow 26 4 :=
  row_of_check select 0x134d34d34d8618befbefbefbef69a6a491d75d75d75d752 26 4 (by decide) (by decide) (by decide +kernel)
private theorem row26K5 : ValidSelect select → GoodRow 26 5 :=
  row_of_check select 0x134d34d34d34d8befbefbefbef69a69d75d75d75d75d752 26 5 (by decide) (by decide) (by decide +kernel)
private theorem row26K6 : ValidSelect select → GoodRow 26 6 :=
  row_of_check select 0x134d34d34d34d3618befbefbfaebae9d75d75d75d75d752 26 6 (by decide) (by decide) (by decide +kernel)
theorem support26 : ∀ k, 0 ≤ k → k ≤ 6 → ValidSelect select → GoodRow 26 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 26 k)) (l := 0) (u := 6) row26K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 26 k)) (l := 1) (u := 6) row26K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 26 k)) (l := 2) (u := 6) row26K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 26 k)) (l := 3) (u := 6) row26K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 26 k)) (l := 4) (u := 6) row26K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 26 k)) (l := 5) (u := 6) row26K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 26 k)) (l := 6) (u := 6) row26K6 ?_
  intro i h₁ h₂
  omega
#print axioms support26

end Erdos151.PriceCheck.Replay
