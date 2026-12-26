import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row39K0 : ValidSelect select → GoodRow 39 0 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 39 0 (by decide) (by decide) (by decide +kernel)
private theorem row39K1 : ValidSelect select → GoodRow 39 1 :=
  row_of_check select 0x104104104104104104104104104104104104104104175d75c71c71c 39 1 (by decide) (by decide) (by decide +kernel)
private theorem row39K2 : ValidSelect select → GoodRow 39 2 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75d75c71c71c 39 2 (by decide) (by decide) (by decide +kernel)
private theorem row39K3 : ValidSelect select → GoodRow 39 3 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 39 3 (by decide) (by decide) (by decide +kernel)
private theorem row39K4 : ValidSelect select → GoodRow 39 4 :=
  row_of_check select 0x10410410410410410410419c104104104104104175d75d75c71c71c 39 4 (by decide) (by decide) (by decide +kernel)
private theorem row39K5 : ValidSelect select → GoodRow 39 5 :=
  row_of_check select 0x10410410410410410419e79c104104104104105d75d75d75c71c71c 39 5 (by decide) (by decide) (by decide +kernel)
private theorem row39K6 : ValidSelect select → GoodRow 39 6 :=
  row_of_check select 0x19e79e79e79e79c10419e79c104104104104105d75d75d75c71c71c 39 6 (by decide) (by decide) (by decide +kernel)
private theorem row39K7 : ValidSelect select → GoodRow 39 7 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75d75c71c71c 39 7 (by decide) (by decide) (by decide +kernel)
private theorem row39K8 : ValidSelect select → GoodRow 39 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 39 8 (by decide) (by decide) (by decide +kernel)
private theorem row39K9 : ValidSelect select → GoodRow 39 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75d69c71c712 39 9 (by decide) (by decide) (by decide +kernel)
private theorem row39K10 : ValidSelect select → GoodRow 39 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75d69c71c712 39 10 (by decide) (by decide) (by decide +kernel)
private theorem row39K11 : ValidSelect select → GoodRow 39 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 39 11 (by decide) (by decide) (by decide +kernel)
private theorem row39K12 : ValidSelect select → GoodRow 39 12 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 39 12 (by decide) (by decide) (by decide +kernel)
private theorem row39K13 : ValidSelect select → GoodRow 39 13 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 39 13 (by decide) (by decide) (by decide +kernel)
private theorem row39K14 : ValidSelect select → GoodRow 39 14 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75d75a69c71c712 39 14 (by decide) (by decide) (by decide +kernel)
private theorem row39K15 : ValidSelect select → GoodRow 39 15 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75d75a69a71c712 39 15 (by decide) (by decide) (by decide +kernel)
private theorem row39K16 : ValidSelect select → GoodRow 39 16 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79dd75d75d75d75d75a69a71c712 39 16 (by decide) (by decide) (by decide +kernel)
private theorem row39K17 : ValidSelect select → GoodRow 39 17 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79dd75d75d75d75d75a69a71c712 39 17 (by decide) (by decide) (by decide +kernel)
private theorem row39K18 : ValidSelect select → GoodRow 39 18 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79dd75d75d75d75d75a69ab5c712 39 18 (by decide) (by decide) (by decide +kernel)
private theorem row39K19 : ValidSelect select → GoodRow 39 19 :=
  row_of_check select 0x165a79e79e79e79e79e79e79e79e79dd75d75d75d75a69a69ab5c712 39 19 (by decide) (by decide) (by decide +kernel)
theorem support39 : ∀ k, 0 ≤ k → k ≤ 19 → ValidSelect select → GoodRow 39 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 0) (u := 19) row39K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 1) (u := 19) row39K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 2) (u := 19) row39K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 3) (u := 19) row39K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 4) (u := 19) row39K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 5) (u := 19) row39K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 6) (u := 19) row39K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 7) (u := 19) row39K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 8) (u := 19) row39K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 9) (u := 19) row39K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 10) (u := 19) row39K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 11) (u := 19) row39K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 12) (u := 19) row39K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 13) (u := 19) row39K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 14) (u := 19) row39K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 15) (u := 19) row39K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 16) (u := 19) row39K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 17) (u := 19) row39K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 18) (u := 19) row39K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 39 k)) (l := 19) (u := 19) row39K19 ?_
  intro i h₁ h₂
  omega
#print axioms support39

end Erdos151.Cap21.Replay
