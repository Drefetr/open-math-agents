import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row37K0 : ValidSelect select → GoodRow 37 0 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 37 0 (by decide) (by decide) (by decide +kernel)
private theorem row37K1 : ValidSelect select → GoodRow 37 1 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75d75c71c71c 37 1 (by decide) (by decide) (by decide +kernel)
private theorem row37K2 : ValidSelect select → GoodRow 37 2 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 37 2 (by decide) (by decide) (by decide +kernel)
private theorem row37K3 : ValidSelect select → GoodRow 37 3 :=
  row_of_check select 0x10410410410410410410419c104104104104104175d75d75c71c71c 37 3 (by decide) (by decide) (by decide +kernel)
private theorem row37K4 : ValidSelect select → GoodRow 37 4 :=
  row_of_check select 0x10410410410670410419e79c104104104104105d75d75d75c71c71c 37 4 (by decide) (by decide) (by decide +kernel)
private theorem row37K5 : ValidSelect select → GoodRow 37 5 :=
  row_of_check select 0x279e79e79e79e79e79c19e79c19c104104104105d75d75d75c71c71c 37 5 (by decide) (by decide) (by decide +kernel)
private theorem row37K6 : ValidSelect select → GoodRow 37 6 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 37 6 (by decide) (by decide) (by decide +kernel)
private theorem row37K7 : ValidSelect select → GoodRow 37 7 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75a69c71c712 37 7 (by decide) (by decide) (by decide +kernel)
private theorem row37K8 : ValidSelect select → GoodRow 37 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 37 8 (by decide) (by decide) (by decide +kernel)
private theorem row37K9 : ValidSelect select → GoodRow 37 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 37 9 (by decide) (by decide) (by decide +kernel)
private theorem row37K10 : ValidSelect select → GoodRow 37 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 37 10 (by decide) (by decide) (by decide +kernel)
private theorem row37K11 : ValidSelect select → GoodRow 37 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 37 11 (by decide) (by decide) (by decide +kernel)
private theorem row37K12 : ValidSelect select → GoodRow 37 12 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75d75a69c71c712 37 12 (by decide) (by decide) (by decide +kernel)
private theorem row37K13 : ValidSelect select → GoodRow 37 13 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75d69a69a71c712 37 13 (by decide) (by decide) (by decide +kernel)
private theorem row37K14 : ValidSelect select → GoodRow 37 14 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79dd75d75d75d75a69a69a71c712 37 14 (by decide) (by decide) (by decide +kernel)
private theorem row37K15 : ValidSelect select → GoodRow 37 15 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79dd75d75d75a69a69a69a71c712 37 15 (by decide) (by decide) (by decide +kernel)
private theorem row37K16 : ValidSelect select → GoodRow 37 16 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c712 37 16 (by decide) (by decide) (by decide +kernel)
private theorem row37K17 : ValidSelect select → GoodRow 37 17 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c712 37 17 (by decide) (by decide) (by decide +kernel)
theorem support37 : ∀ k, 0 ≤ k → k ≤ 17 → ValidSelect select → GoodRow 37 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 0) (u := 17) row37K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 1) (u := 17) row37K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 2) (u := 17) row37K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 3) (u := 17) row37K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 4) (u := 17) row37K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 5) (u := 17) row37K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 6) (u := 17) row37K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 7) (u := 17) row37K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 8) (u := 17) row37K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 9) (u := 17) row37K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 10) (u := 17) row37K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 11) (u := 17) row37K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 12) (u := 17) row37K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 13) (u := 17) row37K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 14) (u := 17) row37K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 15) (u := 17) row37K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 16) (u := 17) row37K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 37 k)) (l := 17) (u := 17) row37K17 ?_
  intro i h₁ h₂
  omega
#print axioms support37

end Erdos151.Cap21.Replay
