import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row36K0 : ValidSelect select → GoodRow 36 0 :=
  row_of_check select 0x104104104104104104104104104104104104104104175d75c71c71c 36 0 (by decide) (by decide) (by decide +kernel)
private theorem row36K1 : ValidSelect select → GoodRow 36 1 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 36 1 (by decide) (by decide) (by decide +kernel)
private theorem row36K2 : ValidSelect select → GoodRow 36 2 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 36 2 (by decide) (by decide) (by decide +kernel)
private theorem row36K3 : ValidSelect select → GoodRow 36 3 :=
  row_of_check select 0x10410410410410410419e79c104104104104104175d75d75c71c71c 36 3 (by decide) (by decide) (by decide +kernel)
private theorem row36K4 : ValidSelect select → GoodRow 36 4 :=
  row_of_check select 0x19e79e79e79e79c10419e79c104104104104105d75d75d75c71c71c 36 4 (by decide) (by decide) (by decide +kernel)
private theorem row36K5 : ValidSelect select → GoodRow 36 5 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 36 5 (by decide) (by decide) (by decide +kernel)
private theorem row36K6 : ValidSelect select → GoodRow 36 6 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75a69c71c712 36 6 (by decide) (by decide) (by decide +kernel)
private theorem row36K7 : ValidSelect select → GoodRow 36 7 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c19c104104105d75d75a69c71c712 36 7 (by decide) (by decide) (by decide +kernel)
private theorem row36K8 : ValidSelect select → GoodRow 36 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 36 8 (by decide) (by decide) (by decide +kernel)
private theorem row36K9 : ValidSelect select → GoodRow 36 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 36 9 (by decide) (by decide) (by decide +kernel)
private theorem row36K10 : ValidSelect select → GoodRow 36 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 36 10 (by decide) (by decide) (by decide +kernel)
private theorem row36K11 : ValidSelect select → GoodRow 36 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75a69a69a71c712 36 11 (by decide) (by decide) (by decide +kernel)
private theorem row36K12 : ValidSelect select → GoodRow 36 12 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79dd75d75d75a69a69a69a71c712 36 12 (by decide) (by decide) (by decide +kernel)
private theorem row36K13 : ValidSelect select → GoodRow 36 13 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79da69d75d69a69a69a69a71c712 36 13 (by decide) (by decide) (by decide +kernel)
private theorem row36K14 : ValidSelect select → GoodRow 36 14 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c712 36 14 (by decide) (by decide) (by decide +kernel)
private theorem row36K15 : ValidSelect select → GoodRow 36 15 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c712 36 15 (by decide) (by decide) (by decide +kernel)
private theorem row36K16 : ValidSelect select → GoodRow 36 16 :=
  row_of_check select 0x166a79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c492 36 16 (by decide) (by decide) (by decide +kernel)
theorem support36 : ∀ k, 0 ≤ k → k ≤ 16 → ValidSelect select → GoodRow 36 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 0) (u := 16) row36K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 1) (u := 16) row36K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 2) (u := 16) row36K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 3) (u := 16) row36K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 4) (u := 16) row36K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 5) (u := 16) row36K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 6) (u := 16) row36K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 7) (u := 16) row36K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 8) (u := 16) row36K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 9) (u := 16) row36K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 10) (u := 16) row36K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 11) (u := 16) row36K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 12) (u := 16) row36K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 13) (u := 16) row36K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 14) (u := 16) row36K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 15) (u := 16) row36K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 36 k)) (l := 16) (u := 16) row36K16 ?_
  intro i h₁ h₂
  omega
#print axioms support36

end Erdos151.Cap21.Replay
