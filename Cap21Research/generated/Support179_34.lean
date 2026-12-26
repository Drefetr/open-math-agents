import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row34K0 : ValidSelect select → GoodRow 34 0 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 34 0 (by decide) (by decide) (by decide +kernel)
private theorem row34K1 : ValidSelect select → GoodRow 34 1 :=
  row_of_check select 0x10410410410410410410679c104104104104104105d75d75c71c71c 34 1 (by decide) (by decide) (by decide +kernel)
private theorem row34K2 : ValidSelect select → GoodRow 34 2 :=
  row_of_check select 0x19e79e79e79e70410419e79c104104104104104175d75d75c71c71c 34 2 (by decide) (by decide) (by decide +kernel)
private theorem row34K3 : ValidSelect select → GoodRow 34 3 :=
  row_of_check select 0x279e79e79e79e79e79e79e79c19c104104104105d75d75d75c71c71c 34 3 (by decide) (by decide) (by decide +kernel)
private theorem row34K4 : ValidSelect select → GoodRow 34 4 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75a69c71c712 34 4 (by decide) (by decide) (by decide +kernel)
private theorem row34K5 : ValidSelect select → GoodRow 34 5 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75a69c71c712 34 5 (by decide) (by decide) (by decide +kernel)
private theorem row34K6 : ValidSelect select → GoodRow 34 6 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 34 6 (by decide) (by decide) (by decide +kernel)
private theorem row34K7 : ValidSelect select → GoodRow 34 7 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 34 7 (by decide) (by decide) (by decide +kernel)
private theorem row34K8 : ValidSelect select → GoodRow 34 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75a69a69c71c712 34 8 (by decide) (by decide) (by decide +kernel)
private theorem row34K9 : ValidSelect select → GoodRow 34 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75a69a69a69c71c712 34 9 (by decide) (by decide) (by decide +kernel)
private theorem row34K10 : ValidSelect select → GoodRow 34 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79da69d75d75a69a69a69a71c712 34 10 (by decide) (by decide) (by decide +kernel)
private theorem row34K11 : ValidSelect select → GoodRow 34 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c492 34 11 (by decide) (by decide) (by decide +kernel)
private theorem row34K12 : ValidSelect select → GoodRow 34 12 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c492 34 12 (by decide) (by decide) (by decide +kernel)
private theorem row34K13 : ValidSelect select → GoodRow 34 13 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c492 34 13 (by decide) (by decide) (by decide +kernel)
private theorem row34K14 : ValidSelect select → GoodRow 34 14 :=
  row_of_check select 0x1a6a79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c492 34 14 (by decide) (by decide) (by decide +kernel)
theorem support34 : ∀ k, 0 ≤ k → k ≤ 14 → ValidSelect select → GoodRow 34 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 0) (u := 14) row34K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 1) (u := 14) row34K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 2) (u := 14) row34K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 3) (u := 14) row34K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 4) (u := 14) row34K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 5) (u := 14) row34K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 6) (u := 14) row34K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 7) (u := 14) row34K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 8) (u := 14) row34K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 9) (u := 14) row34K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 10) (u := 14) row34K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 11) (u := 14) row34K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 12) (u := 14) row34K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 13) (u := 14) row34K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 34 k)) (l := 14) (u := 14) row34K14 ?_
  intro i h₁ h₂
  omega
#print axioms support34

end Erdos151.Cap21.Replay
