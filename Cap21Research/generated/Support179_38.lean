import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row38K0 : ValidSelect select → GoodRow 38 0 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 38 0 (by decide) (by decide) (by decide +kernel)
private theorem row38K1 : ValidSelect select → GoodRow 38 1 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75d75c71c71c 38 1 (by decide) (by decide) (by decide +kernel)
private theorem row38K2 : ValidSelect select → GoodRow 38 2 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 38 2 (by decide) (by decide) (by decide +kernel)
private theorem row38K3 : ValidSelect select → GoodRow 38 3 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 38 3 (by decide) (by decide) (by decide +kernel)
private theorem row38K4 : ValidSelect select → GoodRow 38 4 :=
  row_of_check select 0x10410410410410410410679c104104104104104175d75d75c71c71c 38 4 (by decide) (by decide) (by decide +kernel)
private theorem row38K5 : ValidSelect select → GoodRow 38 5 :=
  row_of_check select 0x19e79e79e79e70410419e79c104104104104105d75d75d75c71c71c 38 5 (by decide) (by decide) (by decide +kernel)
private theorem row38K6 : ValidSelect select → GoodRow 38 6 :=
  row_of_check select 0x279e79e79e79e79e79e79e79c19c104104104105d75d75d75c71c71c 38 6 (by decide) (by decide) (by decide +kernel)
private theorem row38K7 : ValidSelect select → GoodRow 38 7 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 38 7 (by decide) (by decide) (by decide +kernel)
private theorem row38K8 : ValidSelect select → GoodRow 38 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75d69c71c712 38 8 (by decide) (by decide) (by decide +kernel)
private theorem row38K9 : ValidSelect select → GoodRow 38 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75d69c71c712 38 9 (by decide) (by decide) (by decide +kernel)
private theorem row38K10 : ValidSelect select → GoodRow 38 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 38 10 (by decide) (by decide) (by decide +kernel)
private theorem row38K11 : ValidSelect select → GoodRow 38 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 38 11 (by decide) (by decide) (by decide +kernel)
private theorem row38K12 : ValidSelect select → GoodRow 38 12 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 38 12 (by decide) (by decide) (by decide +kernel)
private theorem row38K13 : ValidSelect select → GoodRow 38 13 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75d75a69c71c712 38 13 (by decide) (by decide) (by decide +kernel)
private theorem row38K14 : ValidSelect select → GoodRow 38 14 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75d75a69a71c712 38 14 (by decide) (by decide) (by decide +kernel)
private theorem row38K15 : ValidSelect select → GoodRow 38 15 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79dd75d75d75d75d75a69a71c712 38 15 (by decide) (by decide) (by decide +kernel)
private theorem row38K16 : ValidSelect select → GoodRow 38 16 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79dd75d75d75d75a69a69a71c712 38 16 (by decide) (by decide) (by decide +kernel)
private theorem row38K17 : ValidSelect select → GoodRow 38 17 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79dd75d75d75a69a69a69a71c712 38 17 (by decide) (by decide) (by decide +kernel)
private theorem row38K18 : ValidSelect select → GoodRow 38 18 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79da69d75d69a69a69a69a71c712 38 18 (by decide) (by decide) (by decide +kernel)
theorem support38 : ∀ k, 0 ≤ k → k ≤ 18 → ValidSelect select → GoodRow 38 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 0) (u := 18) row38K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 1) (u := 18) row38K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 2) (u := 18) row38K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 3) (u := 18) row38K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 4) (u := 18) row38K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 5) (u := 18) row38K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 6) (u := 18) row38K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 7) (u := 18) row38K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 8) (u := 18) row38K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 9) (u := 18) row38K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 10) (u := 18) row38K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 11) (u := 18) row38K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 12) (u := 18) row38K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 13) (u := 18) row38K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 14) (u := 18) row38K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 15) (u := 18) row38K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 16) (u := 18) row38K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 17) (u := 18) row38K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 38 k)) (l := 18) (u := 18) row38K18 ?_
  intro i h₁ h₂
  omega
#print axioms support38

end Erdos151.Cap21.Replay
