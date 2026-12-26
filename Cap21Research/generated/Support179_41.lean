import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row41K0 : ValidSelect select → GoodRow 41 0 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 41 0 (by decide) (by decide) (by decide +kernel)
private theorem row41K1 : ValidSelect select → GoodRow 41 1 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 41 1 (by decide) (by decide) (by decide +kernel)
private theorem row41K2 : ValidSelect select → GoodRow 41 2 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 41 2 (by decide) (by decide) (by decide +kernel)
private theorem row41K3 : ValidSelect select → GoodRow 41 3 :=
  row_of_check select 0x104104104104104104104104104104104104104105d75d75c71c71c 41 3 (by decide) (by decide) (by decide +kernel)
private theorem row41K4 : ValidSelect select → GoodRow 41 4 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 41 4 (by decide) (by decide) (by decide +kernel)
private theorem row41K5 : ValidSelect select → GoodRow 41 5 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 41 5 (by decide) (by decide) (by decide +kernel)
private theorem row41K6 : ValidSelect select → GoodRow 41 6 :=
  row_of_check select 0x10410410410410410410679c104104104104104175d75db5c71c71c 41 6 (by decide) (by decide) (by decide +kernel)
private theorem row41K7 : ValidSelect select → GoodRow 41 7 :=
  row_of_check select 0x19e79e79e79e79e70419e79c19c104104104104175d75db5c71c71c 41 7 (by decide) (by decide) (by decide +kernel)
private theorem row41K8 : ValidSelect select → GoodRow 41 8 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 41 8 (by decide) (by decide) (by decide +kernel)
private theorem row41K9 : ValidSelect select → GoodRow 41 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 41 9 (by decide) (by decide) (by decide +kernel)
private theorem row41K10 : ValidSelect select → GoodRow 41 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db5c71c71c 41 10 (by decide) (by decide) (by decide +kernel)
private theorem row41K11 : ValidSelect select → GoodRow 41 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75db6db5c712 41 11 (by decide) (by decide) (by decide +kernel)
private theorem row41K12 : ValidSelect select → GoodRow 41 12 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75d6adb5c712 41 12 (by decide) (by decide) (by decide +kernel)
private theorem row41K13 : ValidSelect select → GoodRow 41 13 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 41 13 (by decide) (by decide) (by decide +kernel)
private theorem row41K14 : ValidSelect select → GoodRow 41 14 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 41 14 (by decide) (by decide) (by decide +kernel)
private theorem row41K15 : ValidSelect select → GoodRow 41 15 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 41 15 (by decide) (by decide) (by decide +kernel)
private theorem row41K16 : ValidSelect select → GoodRow 41 16 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 41 16 (by decide) (by decide) (by decide +kernel)
private theorem row41K17 : ValidSelect select → GoodRow 41 17 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 41 17 (by decide) (by decide) (by decide +kernel)
private theorem row41K18 : ValidSelect select → GoodRow 41 18 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e704104175d75d75a69ab5c712 41 18 (by decide) (by decide) (by decide +kernel)
private theorem row41K19 : ValidSelect select → GoodRow 41 19 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e705d75d75d75d75a69ab5c712 41 19 (by decide) (by decide) (by decide +kernel)
private theorem row41K20 : ValidSelect select → GoodRow 41 20 :=
  row_of_check select 0x165a79e79e79e79e79e79e79e79e79e775d75d75d75d75a69ab5c712 41 20 (by decide) (by decide) (by decide +kernel)
private theorem row41K21 : ValidSelect select → GoodRow 41 21 :=
  row_of_check select 0xa28a28a28a2a79e79e79e79e79e79e775d75d75d75a69a69ab5c712 41 21 (by decide) (by decide) (by decide +kernel)
theorem support41 : ∀ k, 0 ≤ k → k ≤ 21 → ValidSelect select → GoodRow 41 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 0) (u := 21) row41K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 1) (u := 21) row41K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 2) (u := 21) row41K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 3) (u := 21) row41K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 4) (u := 21) row41K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 5) (u := 21) row41K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 6) (u := 21) row41K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 7) (u := 21) row41K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 8) (u := 21) row41K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 9) (u := 21) row41K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 10) (u := 21) row41K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 11) (u := 21) row41K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 12) (u := 21) row41K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 13) (u := 21) row41K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 14) (u := 21) row41K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 15) (u := 21) row41K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 16) (u := 21) row41K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 17) (u := 21) row41K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 18) (u := 21) row41K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 19) (u := 21) row41K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 20) (u := 21) row41K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 41 k)) (l := 21) (u := 21) row41K21 ?_
  intro i h₁ h₂
  omega
#print axioms support41

end Erdos151.Cap21.Replay
