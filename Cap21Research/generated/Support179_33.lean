import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row33K0 : ValidSelect select → GoodRow 33 0 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75d75c71c71c 33 0 (by decide) (by decide) (by decide +kernel)
private theorem row33K1 : ValidSelect select → GoodRow 33 1 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 33 1 (by decide) (by decide) (by decide +kernel)
private theorem row33K2 : ValidSelect select → GoodRow 33 2 :=
  row_of_check select 0x10410410410410410410419c104104104104105d75d75d71c71c71c 33 2 (by decide) (by decide) (by decide +kernel)
private theorem row33K3 : ValidSelect select → GoodRow 33 3 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75d69c71c712 33 3 (by decide) (by decide) (by decide +kernel)
private theorem row33K4 : ValidSelect select → GoodRow 33 4 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75a69c71c712 33 4 (by decide) (by decide) (by decide +kernel)
private theorem row33K5 : ValidSelect select → GoodRow 33 5 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75a69c71c712 33 5 (by decide) (by decide) (by decide +kernel)
private theorem row33K6 : ValidSelect select → GoodRow 33 6 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104175d75d75a69c71c712 33 6 (by decide) (by decide) (by decide +kernel)
private theorem row33K7 : ValidSelect select → GoodRow 33 7 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 33 7 (by decide) (by decide) (by decide +kernel)
private theorem row33K8 : ValidSelect select → GoodRow 33 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75a69a69c71c492 33 8 (by decide) (by decide) (by decide +kernel)
private theorem row33K9 : ValidSelect select → GoodRow 33 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79dd05d75d75a69a69a69c71c492 33 9 (by decide) (by decide) (by decide +kernel)
private theorem row33K10 : ValidSelect select → GoodRow 33 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79da69d75a69a69a69a69a71c492 33 10 (by decide) (by decide) (by decide +kernel)
private theorem row33K11 : ValidSelect select → GoodRow 33 11 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c492 33 11 (by decide) (by decide) (by decide +kernel)
private theorem row33K12 : ValidSelect select → GoodRow 33 12 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c492 33 12 (by decide) (by decide) (by decide +kernel)
private theorem row33K13 : ValidSelect select → GoodRow 33 13 :=
  row_of_check select 0x1a6a79e79e79e79e79e79e79e79da9da69a69a69a69a69a69a71c492 33 13 (by decide) (by decide) (by decide +kernel)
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

end Erdos151.Cap21.Replay
