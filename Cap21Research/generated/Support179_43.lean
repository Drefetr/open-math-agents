import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private theorem row43K0 : ValidSelect select → GoodRow 43 0 :=
  row_of_check select 0x104104104104104104104104104104104104104104104104105c71c 43 0 (by decide) (by decide) (by decide +kernel)
private theorem row43K1 : ValidSelect select → GoodRow 43 1 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 43 1 (by decide) (by decide) (by decide +kernel)
private theorem row43K2 : ValidSelect select → GoodRow 43 2 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 43 2 (by decide) (by decide) (by decide +kernel)
private theorem row43K3 : ValidSelect select → GoodRow 43 3 :=
  row_of_check select 0x104104104104104104104104104104104104104104104105c71c71c 43 3 (by decide) (by decide) (by decide +kernel)
private theorem row43K4 : ValidSelect select → GoodRow 43 4 :=
  row_of_check select 0x104104104104104104104104104104104104104104174175c71c71c 43 4 (by decide) (by decide) (by decide +kernel)
private theorem row43K5 : ValidSelect select → GoodRow 43 5 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75d75c71c71c 43 5 (by decide) (by decide) (by decide +kernel)
private theorem row43K6 : ValidSelect select → GoodRow 43 6 :=
  row_of_check select 0x10410410410410410410419c104104104104104105d75db6db5c71c 43 6 (by decide) (by decide) (by decide +kernel)
private theorem row43K7 : ValidSelect select → GoodRow 43 7 :=
  row_of_check select 0x10410410410410410410679c104104104104104105d75db6db5c71c 43 7 (by decide) (by decide) (by decide +kernel)
private theorem row43K8 : ValidSelect select → GoodRow 43 8 :=
  row_of_check select 0x19e79e79e79e70410419e79c104104104104104105d75db5c71c71c 43 8 (by decide) (by decide) (by decide +kernel)
private theorem row43K9 : ValidSelect select → GoodRow 43 9 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104104175d75db6db5c71c 43 9 (by decide) (by decide) (by decide +kernel)
private theorem row43K10 : ValidSelect select → GoodRow 43 10 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104104175d75db6db5c71c 43 10 (by decide) (by decide) (by decide +kernel)
private theorem row43K11 : ValidSelect select → GoodRow 43 11 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79c104104104105d75d75db6db5c71c 43 11 (by decide) (by decide) (by decide +kernel)
private theorem row43K12 : ValidSelect select → GoodRow 43 12 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75db6db5c71c 43 12 (by decide) (by decide) (by decide +kernel)
private theorem row43K13 : ValidSelect select → GoodRow 43 13 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75db6db5c712 43 13 (by decide) (by decide) (by decide +kernel)
private theorem row43K14 : ValidSelect select → GoodRow 43 14 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75db6db5c712 43 14 (by decide) (by decide) (by decide +kernel)
private theorem row43K15 : ValidSelect select → GoodRow 43 15 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75a6adb5c712 43 15 (by decide) (by decide) (by decide +kernel)
private theorem row43K16 : ValidSelect select → GoodRow 43 16 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104105d75d75a6adb5c712 43 16 (by decide) (by decide) (by decide +kernel)
private theorem row43K17 : ValidSelect select → GoodRow 43 17 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 43 17 (by decide) (by decide) (by decide +kernel)
private theorem row43K18 : ValidSelect select → GoodRow 43 18 :=
  row_of_check select 0x279e79e79e79e79e79e79e79e79e79c104104175d75d75a6adb5c712 43 18 (by decide) (by decide) (by decide +kernel)
private theorem row43K19 : ValidSelect select → GoodRow 43 19 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e704104175d75d75a6adb5c712 43 19 (by decide) (by decide) (by decide +kernel)
private theorem row43K20 : ValidSelect select → GoodRow 43 20 :=
  row_of_check select 0x169e79e79e79e79e79e79e79e79e79e704104175d75d75a6adb5c712 43 20 (by decide) (by decide) (by decide +kernel)
private theorem row43K21 : ValidSelect select → GoodRow 43 21 :=
  row_of_check select 0x1628a28a28a2a79e79e79e79e79e79e704104175d75d75a69ab5c712 43 21 (by decide) (by decide) (by decide +kernel)
private theorem row43K22 : ValidSelect select → GoodRow 43 22 :=
  row_of_check select 0xa28a28a28a28a9e79e79e79e79e79e704104175d75d75a69ab5c712 43 22 (by decide) (by decide) (by decide +kernel)
private theorem row43K23 : ValidSelect select → GoodRow 43 23 :=
  row_of_check select 0xa28a28a28a28a2a79e79e79e79e79d659658159d75d75a69ab5c712 43 23 (by decide) (by decide) (by decide +kernel)
theorem support43 : ∀ k, 0 ≤ k → k ≤ 23 → ValidSelect select → GoodRow 43 k := by
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 0) (u := 23) row43K0 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 1) (u := 23) row43K1 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 2) (u := 23) row43K2 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 3) (u := 23) row43K3 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 4) (u := 23) row43K4 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 5) (u := 23) row43K5 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 6) (u := 23) row43K6 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 7) (u := 23) row43K7 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 8) (u := 23) row43K8 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 9) (u := 23) row43K9 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 10) (u := 23) row43K10 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 11) (u := 23) row43K11 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 12) (u := 23) row43K12 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 13) (u := 23) row43K13 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 14) (u := 23) row43K14 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 15) (u := 23) row43K15 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 16) (u := 23) row43K16 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 17) (u := 23) row43K17 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 18) (u := 23) row43K18 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 19) (u := 23) row43K19 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 20) (u := 23) row43K20 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 21) (u := 23) row43K21 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 22) (u := 23) row43K22 ?_
  refine closedNext (P := (fun k => ValidSelect select → GoodRow 43 k)) (l := 23) (u := 23) row43K23 ?_
  intro i h₁ h₂
  omega
#print axioms support43

end Erdos151.Cap21.Replay
