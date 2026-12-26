import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row42K0 : ValidSelect select → GoodRow 42 0 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 42 0 (by decide) (by decide) (by decide +kernel)
private theorem row42K1 : ValidSelect select → GoodRow 42 1 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 42 1 (by decide) (by decide) (by decide +kernel)
private theorem row42K2 : ValidSelect select → GoodRow 42 2 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 42 2 (by decide) (by decide) (by decide +kernel)
private theorem row42K3 : ValidSelect select → GoodRow 42 3 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 42 3 (by decide) (by decide) (by decide +kernel)
private theorem row42K4 : ValidSelect select → GoodRow 42 4 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75d75c71c71c 42 4 (by decide) (by decide) (by decide +kernel)
private theorem row42K5 : ValidSelect select → GoodRow 42 5 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 42 5 (by decide) (by decide) (by decide +kernel)
private theorem row42K6 : ValidSelect select → GoodRow 42 6 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75db5c71c71c 42 6 (by decide) (by decide) (by decide +kernel)
private theorem row42K7 : ValidSelect select → GoodRow 42 7 :=
  row_of_check select 0x10410410419e70410419e79c104104104104104105d75db5c71c71c 42 7 (by decide) (by decide) (by decide +kernel)
private theorem row42K8 : ValidSelect select → GoodRow 42 8 :=
  row_of_check select 0x19e79e79e79e79e79c19e79c19c104104104104175d75db5c71c71c 42 8 (by decide) (by decide) (by decide +kernel)
private theorem row42K9 : ValidSelect select → GoodRow 42 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104104175d75db5c71c71c 42 9 (by decide) (by decide) (by decide +kernel)
private theorem row42K10 : ValidSelect select → GoodRow 42 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 42 10 (by decide) (by decide) (by decide +kernel)
private theorem row42K11 : ValidSelect select → GoodRow 42 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c19c104104105d75d75db5c71c71c 42 11 (by decide) (by decide) (by decide +kernel)
private theorem row42K12 : ValidSelect select → GoodRow 42 12 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75db6db5c712 42 12 (by decide) (by decide) (by decide +kernel)
private theorem row42K13 : ValidSelect select → GoodRow 42 13 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75d6adb5c712 42 13 (by decide) (by decide) (by decide +kernel)
private theorem row42K14 : ValidSelect select → GoodRow 42 14 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75a6adb5c712 42 14 (by decide) (by decide) (by decide +kernel)
private theorem row42K15 : ValidSelect select → GoodRow 42 15 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 42 15 (by decide) (by decide) (by decide +kernel)
private theorem row42K16 : ValidSelect select → GoodRow 42 16 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 42 16 (by decide) (by decide) (by decide +kernel)
private theorem row42K17 : ValidSelect select → GoodRow 42 17 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 42 17 (by decide) (by decide) (by decide +kernel)
private theorem row42K18 : ValidSelect select → GoodRow 42 18 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 42 18 (by decide) (by decide) (by decide +kernel)
private theorem row42K19 : ValidSelect select → GoodRow 42 19 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e704104175d75d75a69ab5c712 42 19 (by decide) (by decide) (by decide +kernel)
private theorem row42K20 : ValidSelect select → GoodRow 42 20 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e704104175d75d75a69ab5c712 42 20 (by decide) (by decide) (by decide +kernel)
private theorem row42K21 : ValidSelect select → GoodRow 42 21 :=
  row_of_check select 0x1628a28a28a2a79e79e79e79e79e79e705d75d75d75d75a69ab5c712 42 21 (by decide) (by decide) (by decide +kernel)
private theorem row42K22 : ValidSelect select → GoodRow 42 22 :=
  row_of_check select 0xa28a28a28a28a2a79e79e79e79e79e759d75d75d75a69a69ab5c712 42 22 (by decide) (by decide) (by decide +kernel)
theorem support42 : ∀ k, 0 ≤ k → k ≤ 22 → ValidSelect select → GoodRow 42 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 0) (u := 22) row42K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 1) (u := 22) row42K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 2) (u := 22) row42K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 3) (u := 22) row42K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 4) (u := 22) row42K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 5) (u := 22) row42K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 6) (u := 22) row42K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 7) (u := 22) row42K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 8) (u := 22) row42K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 9) (u := 22) row42K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 10) (u := 22) row42K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 11) (u := 22) row42K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 12) (u := 22) row42K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 13) (u := 22) row42K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 14) (u := 22) row42K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 15) (u := 22) row42K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 16) (u := 22) row42K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 17) (u := 22) row42K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 18) (u := 22) row42K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 19) (u := 22) row42K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 20) (u := 22) row42K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 21) (u := 22) row42K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 42 k)) (l := 22) (u := 22) row42K22 ?_
  intro i h₁ h₂
  omega
#print axioms support42

end Erdos151.Cap21.Replay
