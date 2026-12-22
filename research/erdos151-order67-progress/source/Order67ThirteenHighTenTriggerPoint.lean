import Order67ThirteenHighTenExteriorHistogramCheck

/-! Dual weight eleven forces a seven exchange even at bonus 21. -/
namespace Erdos151.Order67.EightExterior

def triggerOK (d g l : Nat) : Prop :=
  (¬(d=4 ∧ ((g=8 ∧ 7≤l) ∨ (g=9 ∧ 6≤l))) →
    ¬(d=2 ∧ g=7 ∧ 8≤l) → 11*(g-5)+5*l≤60+3*d) ∧
  (d≤2 → g≤8 ∧ 4*(g-5)+l≤18 ∧
    (18≤4*(g-5)+l → (d=2 ∧ g=7 ∧ 10≤l) ∨ (g=8 ∧ l=6)))

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 500000
instance (d g l : Nat) : Decidable (triggerOK d g l) := by unfold triggerOK; infer_instance

def triggerScan := (List.range 6).all fun d => (List.range 11).all fun g => (List.range 14).all fun l =>
  !rowOK d g l false false || decide (triggerOK d g l)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem trigger_scan : triggerScan=true := by decide

theorem trigger_ok {d g l : Nat} (h : rowOK d g l false false=true) : triggerOK d g l := by
  have r := h
  simp only [rowOK,decide_eq_true_eq] at r
  have cut {a : Nat} {f : Nat → Bool} {j : Nat} (h : (List.range a).all f=true) (hj : j<a) :
      f j=true := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  have z := @cut 6 _ d trigger_scan (by omega)
  have y := @cut 11 _ g z (by omega)
  have x := @cut 14 _ l y (by omega)
  simpa only [h,Bool.not_true,Bool.false_or,decide_eq_true_eq] using x

#print axioms trigger_scan
#print axioms trigger_ok
end Erdos151.Order67.EightExterior
