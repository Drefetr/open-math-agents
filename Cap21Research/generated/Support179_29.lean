import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row29K0 : ValidSelect select → GoodRow 29 0 :=
  row_of_check select 0x104104104104104104104104104104104104104175275249c71c492 29 0 (by decide) (by decide) (by decide +kernel)
private theorem row29K1 : ValidSelect select → GoodRow 29 1 :=
  row_of_check select 0x104104104104104104104104104104104104105d75275249c71c492 29 1 (by decide) (by decide) (by decide +kernel)
private theorem row29K2 : ValidSelect select → GoodRow 29 2 :=
  row_of_check select 0x104104104104104104104104104104104104105d75275249c71c492 29 2 (by decide) (by decide) (by decide +kernel)
private theorem row29K3 : ValidSelect select → GoodRow 29 3 :=
  row_of_check select 0x104104104104104104104104104104104104175d75275249c71c492 29 3 (by decide) (by decide) (by decide +kernel)
private theorem row29K4 : ValidSelect select → GoodRow 29 4 :=
  row_of_check select 0x10410410410410410410419c104104104104175d75275249c71c492 29 4 (by decide) (by decide) (by decide +kernel)
private theorem row29K5 : ValidSelect select → GoodRow 29 5 :=
  row_of_check select 0x10410410410410410679e79c104104105d75d75d75249249c71c492 29 5 (by decide) (by decide) (by decide +kernel)
private theorem row29K6 : ValidSelect select → GoodRow 29 6 :=
  row_of_check select 0x10410410410679e79e79e79c19c105d75d75d75d75249249c71c492 29 6 (by decide) (by decide) (by decide +kernel)
private theorem row29K7 : ValidSelect select → GoodRow 29 7 :=
  row_of_check select 0x10670679e79e79e79e79e79e79dd75d75d75d75d75249249c71c492 29 7 (by decide) (by decide) (by decide +kernel)
private theorem row29K8 : ValidSelect select → GoodRow 29 8 :=
  row_of_check select 0x1a9e79e79e79e79e79e79e79e79dd75d75d75d75a69269249c71c492 29 8 (by decide) (by decide) (by decide +kernel)
private theorem row29K9 : ValidSelect select → GoodRow 29 9 :=
  row_of_check select 0x1a6a79e79e79e79e79e79e79e79dd75a69d75d69a69a69269c71c492 29 9 (by decide) (by decide) (by decide +kernel)
theorem support29 : ∀ k, 0 ≤ k → k ≤ 9 → ValidSelect select → GoodRow 29 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 0) (u := 9) row29K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 1) (u := 9) row29K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 2) (u := 9) row29K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 3) (u := 9) row29K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 4) (u := 9) row29K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 5) (u := 9) row29K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 6) (u := 9) row29K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 7) (u := 9) row29K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 8) (u := 9) row29K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 29 k)) (l := 9) (u := 9) row29K9 ?_
  intro i h₁ h₂
  omega
#print axioms support29

end Erdos151.Cap21.Replay
