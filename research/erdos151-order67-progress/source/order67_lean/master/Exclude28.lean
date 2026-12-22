import order67_lean.master.WeightedBudget
import order67_lean.master.Prices28E8
import order67_lean.master.Prices28E24
import order67_lean.master.Prices28E40
import order67_lean.master.Prices28E56

/-! The four historical price vectors of StrongerDeletion at 28 highs.
The numerical checks use the minimum length-dependent budget m and
g = debt - b. The cost of increasing b is 44 per unit, covered by the
sum of the excess and debt rates. In the last slice we retain an extra
40 per unit of guaranteed excess above m. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {r : V → Nat}

private def check28 (c : Book) (n : Nat) (g d extra : Int) : Bool :=
  let m := 18 + 8*(n : Int)
  decide (300000000 * (weightedLoss n m g - d) + c.one ≤
    c.live * (27+(n : Int)) + c.e * m + c.debt * (m+g) + (c.f.cut : Int) +
      12000000000 * max 0 (extra - m))

private theorem checked28 {c : Book} {top n : Nat} {g d extra : Int}
    (scan : (List.range (top+1)).all (fun i => (List.range 196).all fun x =>
      check28 c i x d extra) = true) (hi : n ≤ top) (lo : 0 ≤ g) (lim : g ≤ 195) :
    check28 c n g d extra = true := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp scan n
    (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega))
  rwa [Int.toNat_of_nonneg lo] at t

set_option maxHeartbeats 20000000 in
private theorem scan8 : (List.range (0+1)).all (fun i => (List.range 196).all fun x =>
    check28 p28_e8 i x 0 0) = true := by decide +kernel

theorem price28_e8 (k : K4Free G) (cap : Cap G) (eq : highCount G = 28)
    (L : Links G r) (h : Inputs L) (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 22)
    {n : Nat} {b : Int} (t : 27+n ≤ supportSize G) (base : 18 + 8*(n : Int) ≤ b)
    (eb : b ≤ exc (J G)) (db : b ≤ debt G)
    (paid : 87 * 1336 ≤ wScore G r (weightedLoss n b (debt G - b))) : False := by
  have size := support_bound k cap
  have debtHi := debt_upper G
  have ck := checked28 (n := n) (g := debt G - b) scan8 (by omega) (by omega) (by omega)
  simp only [check28,decide_eq_true_eq] at ck
  let m := 18 + 8*(n : Int)
  change 300000000 * (weightedLoss n m (debt G - b) - 0) + (-9938722986) ≤
    1134124780 * (27+(n : Int)) + 10351953294 * m + 6600000000 * (m+(debt G-b)) + 0 +
      12000000000 * max 0 (0 - m) at ck
  have cut : WeightedCut p28_e8 G (weightedLoss n b (debt G - b) - 0) := by
    change 100000000 * (3 * (weightedLoss n b (debt G - b) - 0)) -
      (1134124780 * (supportSize G : Int) + 10351953294 * exc (J G) + 6600000000 * debt G) + (-9938722986) ≤ 0
    unfold weightedLoss at ck ⊢
    unfold m at ck
    omega
  have cert := weighted_bound k cap eq L h p28_e8_checked p28_e8_private cut
  rw [p28_e8_upper] at cert
  unfold scale wScore at *
  omega

set_option maxHeartbeats 20000000 in
private theorem scan24 : (List.range (2+1)).all (fun i => (List.range 196).all fun x =>
    check28 p28_e24 i x 0 0) = true := by decide +kernel

theorem price28_e24 (k : K4Free G) (cap : Cap G) (eq : highCount G = 28)
    (L : Links G r) (h : Inputs L) (lo : 24 ≤ exc (J G)) (hi : exc (J G) ≤ 38)
    {n : Nat} {b : Int} (t : 27+n ≤ supportSize G) (base : 18 + 8*(n : Int) ≤ b)
    (eb : b ≤ exc (J G)) (db : b ≤ debt G)
    (paid : 87 * 1336 ≤ wScore G r (weightedLoss n b (debt G - b))) : False := by
  have size := support_bound k cap
  have debtHi := debt_upper G
  have ck := checked28 (n := n) (g := debt G - b) scan24 (by omega) (by omega) (by omega)
  simp only [check28,decide_eq_true_eq] at ck
  let m := 18 + 8*(n : Int)
  change 300000000 * (weightedLoss n m (debt G - b) - 0) + (124215522676) ≤
    3462930033 * (27+(n : Int)) + 7763794248 * m + 10200000000 * (m+(debt G-b)) + 0 +
      12000000000 * max 0 (0 - m) at ck
  have cut : WeightedCut p28_e24 G (weightedLoss n b (debt G - b) - 0) := by
    change 100000000 * (3 * (weightedLoss n b (debt G - b) - 0)) -
      (3462930033 * (supportSize G : Int) + 7763794248 * exc (J G) + 10200000000 * debt G) + (124215522676) ≤ 0
    unfold weightedLoss at ck ⊢
    unfold m at ck
    omega
  have cert := weighted_bound k cap eq L h p28_e24_checked p28_e24_private cut
  rw [p28_e24_upper] at cert
  unfold scale wScore at *
  omega

set_option maxHeartbeats 20000000 in
private theorem scan40 : (List.range (4+1)).all (fun i => (List.range 196).all fun x =>
    check28 p28_e40 i x 45 0) = true := by decide +kernel

theorem price28_e40 (k : K4Free G) (cap : Cap G) (eq : highCount G = 28)
    (L : Links G r) (h : Inputs L) (lo : 40 ≤ exc (J G)) (hi : exc (J G) ≤ 54)
    {n : Nat} {b : Int} (t : 27+n ≤ supportSize G) (base : 18 + 8*(n : Int) ≤ b)
    (eb : b ≤ exc (J G)) (db : b ≤ debt G)
    (paid : 87 * 1336 ≤ wScore G r (weightedLoss n b (debt G - b))) : False := by
  have size := support_bound k cap
  have debtHi := debt_upper G
  have ck := checked28 (n := n) (g := debt G - b) scan40 (by omega) (by omega) (by omega)
  simp only [check28,decide_eq_true_eq] at ck
  let m := 18 + 8*(n : Int)
  change 300000000 * (weightedLoss n m (debt G - b) - 45) + (187014285714) ≤
    4485714286 * (27+(n : Int)) + 5928571429 * m + 13200000000 * (m+(debt G-b)) + 0 +
      12000000000 * max 0 (0 - m) at ck
  have cut : WeightedCut p28_e40 G (weightedLoss n b (debt G - b) - 45) := by
    change 100000000 * (3 * (weightedLoss n b (debt G - b) - 45)) -
      (4485714286 * (supportSize G : Int) + 5928571429 * exc (J G) + 13200000000 * debt G) + (187014285714) ≤ 0
    unfold weightedLoss at ck ⊢
    unfold m at ck
    omega
  have cert := weighted_bound k cap eq L h p28_e40_checked p28_e40_private cut
  rw [p28_e40_upper] at cert
  unfold scale wScore at *
  omega

set_option maxHeartbeats 20000000 in
private theorem scan56 : (List.range (8+1)).all (fun i => (List.range 196).all fun x =>
    check28 p28_e56 i x 275 56) = true := by decide +kernel

theorem price28_e56 (k : K4Free G) (cap : Cap G) (eq : highCount G = 28)
    (L : Links G r) (h : Inputs L) (lo : 56 ≤ exc (J G)) (hi : exc (J G) ≤ 88)
    {n : Nat} {b : Int} (t : 27+n ≤ supportSize G) (base : 18 + 8*(n : Int) ≤ b)
    (eb : b ≤ exc (J G)) (db : b ≤ debt G)
    (paid : 87 * 1336 ≤ wScore G r (weightedLoss n b (debt G - b))) : False := by
  have size := support_bound k cap
  have debtHi := debt_upper G
  have ck := checked28 (n := n) (g := debt G - b) scan56 (by omega) (by omega) (by omega)
  simp only [check28,decide_eq_true_eq] at ck
  let m := 18 + 8*(n : Int)
  change 300000000 * (weightedLoss n m (debt G - b) - 275) + (796523776523) ≤
    6950000000 * (27+(n : Int)) + 19769888866 * m + 8135000000 * (m+(debt G-b)) + 27 +
      12000000000 * max 0 (56 - m) at ck
  have cut : WeightedCut p28_e56 G (weightedLoss n b (debt G - b) - 275) := by
    change 100000000 * (3 * (weightedLoss n b (debt G - b) - 275)) -
      (6950000000 * (supportSize G : Int) + 19769888866 * exc (J G) + 8135000000 * debt G) + (796523776523) ≤ 27
    unfold weightedLoss at ck ⊢
    unfold m at ck
    omega
  have cert := weighted_bound k cap eq L h p28_e56_checked p28_e56_private cut
  rw [p28_e56_upper] at cert
  unfold scale wScore at *
  omega

theorem exclude28 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 28)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 88)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (src : Inputs L) (ret : ∀ x, Retains G x (r x)) : False := by
  have size := support_bound k cap
  obtain ⟨n,b,t,base,eb,db,paid⟩ :=
    weighted_payment k cap stop bad (by omega) fl ex hi nine ten ret
  have := internal_even G
  by_cases h : exc (J G) ≤ 22
  · exact price28_e8 k cap eq L src lo h t base eb db paid
  by_cases h' : exc (J G) ≤ 38
  · exact price28_e24 k cap eq L src (by omega) h' t base eb db paid
  by_cases h'' : exc (J G) ≤ 54
  · exact price28_e40 k cap eq L src (by omega) h'' t base eb db paid
  exact price28_e56 k cap eq L src (by omega) hi t base eb db paid

end Erdos151.Order67.Master
