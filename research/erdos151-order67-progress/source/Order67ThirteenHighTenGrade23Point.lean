import Order67ThirteenHighTenExteriorHistogramCheck

/-! Pointwise score and equality conditions on exterior rows with no pivot. -/
namespace Erdos151.Order67.EightExterior

def lowScore (i : Nat) := if i=1 then 12 else if i=2 then 14 else 13
def highScore (i : Nat) := if i=3 then 21 else 18

def pointOK (d g l : Nat) : Prop :=
  (¬(d=2 ∧ g=7 ∧ 8≤l) →
    2*(g-5)+l≤11+d ∧
    (11+d≤2*(g-5)+l → (d=1 ∧ g≤8) ∨ (d=2 ∧ g=6 ∧ 10≤l) ∨ (d=4 ∧ g≤9))) ∧
  (d≤3 → 2*(g-5)+l≤lowScore d ∧ 4*(g-5)+l≤highScore d ∧
    (highScore d≤4*(g-5)+l+1 →
      (d=1 ∧ g=8) ∨ (d=2 ∧ 7≤g ∧ (g=7 → 9≤l)) ∨ (d=3 ∧ g=9)))

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
instance (d g l : Nat) : Decidable (pointOK d g l) := by unfold pointOK; infer_instance

def pointScan := (List.range 6).all fun d => (List.range 11).all fun g => (List.range 14).all fun l =>
  !rowOK d g l false false || decide (pointOK d g l)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem point_scan : pointScan=true := by decide

theorem point_ok {d g l : Nat} (h : rowOK d g l false false=true) : pointOK d g l := by
  have r := h
  simp only [rowOK,decide_eq_true_eq] at r
  have cut {a : Nat} {f : Nat → Bool} {j : Nat} (h : (List.range a).all f=true) (hj : j<a) :
      f j=true := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have z := @cut 6 _ d point_scan (by omega)
  have y := @cut 11 _ g z (by omega)
  have x := @cut 14 _ l y (by omega)
  simpa only [h,Bool.not_true,Bool.false_or,decide_eq_true_eq] using x

#print axioms point_scan
#print axioms point_ok
end Erdos151.Order67.EightExterior
