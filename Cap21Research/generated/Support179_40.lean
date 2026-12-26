import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row40K0 : ValidSelect select → GoodRow 40 0 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 40 0 (by decide) (by decide) (by decide +kernel)
private theorem row40K1 : ValidSelect select → GoodRow 40 1 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 40 1 (by decide) (by decide) (by decide +kernel)
private theorem row40K2 : ValidSelect select → GoodRow 40 2 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75d75c71c71c 40 2 (by decide) (by decide) (by decide +kernel)
private theorem row40K3 : ValidSelect select → GoodRow 40 3 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75d75c71c71c 40 3 (by decide) (by decide) (by decide +kernel)
private theorem row40K4 : ValidSelect select → GoodRow 40 4 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 40 4 (by decide) (by decide) (by decide +kernel)
private theorem row40K5 : ValidSelect select → GoodRow 40 5 :=
  row_of_check select 0x10410410410410410410419c104104104104104175d75d75c71c71c 40 5 (by decide) (by decide) (by decide +kernel)
private theorem row40K6 : ValidSelect select → GoodRow 40 6 :=
  row_of_check select 0x10410410410670410419e79c104104104104104175d75d75c71c71c 40 6 (by decide) (by decide) (by decide +kernel)
private theorem row40K7 : ValidSelect select → GoodRow 40 7 :=
  row_of_check select 0x279e79e79e79e79e79e79e79c19c104104104105d75d75db5c71c71c 40 7 (by decide) (by decide) (by decide +kernel)
private theorem row40K8 : ValidSelect select → GoodRow 40 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 40 8 (by decide) (by decide) (by decide +kernel)
private theorem row40K9 : ValidSelect select → GoodRow 40 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 40 9 (by decide) (by decide) (by decide +kernel)
private theorem row40K10 : ValidSelect select → GoodRow 40 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75db5c71c712 40 10 (by decide) (by decide) (by decide +kernel)
private theorem row40K11 : ValidSelect select → GoodRow 40 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75d69c71c712 40 11 (by decide) (by decide) (by decide +kernel)
private theorem row40K12 : ValidSelect select → GoodRow 40 12 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75d69c71c712 40 12 (by decide) (by decide) (by decide +kernel)
private theorem row40K13 : ValidSelect select → GoodRow 40 13 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 40 13 (by decide) (by decide) (by decide +kernel)
private theorem row40K14 : ValidSelect select → GoodRow 40 14 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 40 14 (by decide) (by decide) (by decide +kernel)
private theorem row40K15 : ValidSelect select → GoodRow 40 15 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a69c71c712 40 15 (by decide) (by decide) (by decide +kernel)
private theorem row40K16 : ValidSelect select → GoodRow 40 16 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104174175d75d75a69a71c712 40 16 (by decide) (by decide) (by decide +kernel)
private theorem row40K17 : ValidSelect select → GoodRow 40 17 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e705d75d75d75d75a69ab5c712 40 17 (by decide) (by decide) (by decide +kernel)
private theorem row40K18 : ValidSelect select → GoodRow 40 18 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e775d75d75d75d75a69ab5c712 40 18 (by decide) (by decide) (by decide +kernel)
private theorem row40K19 : ValidSelect select → GoodRow 40 19 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e775d75d75d75d75a69ab5c712 40 19 (by decide) (by decide) (by decide +kernel)
private theorem row40K20 : ValidSelect select → GoodRow 40 20 :=
  row_of_check select 0x165a79e79e79e79e79e79e79e79e79e775d75d75d75a69a69ab5c712 40 20 (by decide) (by decide) (by decide +kernel)
theorem support40 : ∀ k, 0 ≤ k → k ≤ 20 → ValidSelect select → GoodRow 40 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 0) (u := 20) row40K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 1) (u := 20) row40K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 2) (u := 20) row40K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 3) (u := 20) row40K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 4) (u := 20) row40K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 5) (u := 20) row40K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 6) (u := 20) row40K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 7) (u := 20) row40K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 8) (u := 20) row40K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 9) (u := 20) row40K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 10) (u := 20) row40K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 11) (u := 20) row40K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 12) (u := 20) row40K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 13) (u := 20) row40K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 14) (u := 20) row40K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 15) (u := 20) row40K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 16) (u := 20) row40K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 17) (u := 20) row40K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 18) (u := 20) row40K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 19) (u := 20) row40K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 40 k)) (l := 20) (u := 20) row40K20 ?_
  intro i h₁ h₂
  omega
#print axioms support40

end Erdos151.Cap21.Replay
