import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row32K0 : ValidSelect select → GoodRow 32 0 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75249c71c71c 32 0 (by decide) (by decide) (by decide +kernel)
private theorem row32K1 : ValidSelect select → GoodRow 32 1 :=
  row_of_check select 0x104104104104104104104104104104104104104175d75249c71c71c 32 1 (by decide) (by decide) (by decide +kernel)
private theorem row32K2 : ValidSelect select → GoodRow 32 2 :=
  row_of_check select 0x10410410410679e79e79e79c104104104104105d75d75249c71c712 32 2 (by decide) (by decide) (by decide +kernel)
private theorem row32K3 : ValidSelect select → GoodRow 32 3 :=
  row_of_check select 0x10670419e79e79e79e79e79c104104104104105d75d75249c71c712 32 3 (by decide) (by decide) (by decide +kernel)
private theorem row32K4 : ValidSelect select → GoodRow 32 4 :=
  row_of_check select 0x19e79e79e79e79e79e79e79e79c104104104105d75d75269c71c712 32 4 (by decide) (by decide) (by decide +kernel)
private theorem row32K5 : ValidSelect select → GoodRow 32 5 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104175d75d75a69c71c712 32 5 (by decide) (by decide) (by decide +kernel)
private theorem row32K6 : ValidSelect select → GoodRow 32 6 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104175d75d75a69c71c492 32 6 (by decide) (by decide) (by decide +kernel)
private theorem row32K7 : ValidSelect select → GoodRow 32 7 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75d69a69c71c492 32 7 (by decide) (by decide) (by decide +kernel)
private theorem row32K8 : ValidSelect select → GoodRow 32 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c105d75d75d75a69a69c71c492 32 8 (by decide) (by decide) (by decide +kernel)
private theorem row32K9 : ValidSelect select → GoodRow 32 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79dd75d75d75a69a69a69c71c492 32 9 (by decide) (by decide) (by decide +kernel)
private theorem row32K10 : ValidSelect select → GoodRow 32 10 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69c71c492 32 10 (by decide) (by decide) (by decide +kernel)
private theorem row32K11 : ValidSelect select → GoodRow 32 11 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79e79da69a69a69a69a69a69a71c492 32 11 (by decide) (by decide) (by decide +kernel)
private theorem row32K12 : ValidSelect select → GoodRow 32 12 :=
  row_of_check select 0x1a6a79e79e79e79e79e79e79e79da69a69a69a69a69a69a69a71c492 32 12 (by decide) (by decide) (by decide +kernel)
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

end Erdos151.Cap21.Replay
