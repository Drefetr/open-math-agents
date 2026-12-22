import order67_lean.master.WeightedBase
import order67_lean.selection32.ReducedFloors

/-! The weighted terminal comparison of StrongerDeletion. Each painted
comparison contains the remaining bare graph on the same set. Its
degree charge therefore dominates the residual bare charge. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices ComparisonFloors
variable {G : Host} {P : Set67}

/-- Index by the number of deletions, including the initial comparison. -/
def weightedBounds : List Nat := 38652 :: strongPay

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem reducedPay : checkPay Selection32.reduced12 strongPay strongLines = true := by
  decide +kernel

private theorem weighted_side (nine : Selection32.Nine34) (ten : Ten)
    (cap : Cap G) {F : Host} (ok : ComparisonOK G P F)
    {j : Nat} (sz : count P + j = 67) (lim : j ≤ 12) :
    (val weightedBounds j : Int) + bill F P fee28 ≤ 58 * mass F P P := by
  have prev := Selection32.validReduced12 nine ten
  cases j with
  | zero =>
    have chk : price 12 67 Selection32.reduced12 fee28
        58 101 102 58842 = true := by decide +kernel
    have := weighted prev ok.triangleFree (fromComparison cap ok)
      (show count P = 67 by omega) (by decide : (0 : Int) ≤ 101) chk
    change (38652 : Int) + _ ≤ _
    omega
  | succ j =>
    exact terminal prev reducedPay (j := j+1) (by omega) lim
      ok.triangleFree (fromComparison cap ok) (by omega)

private theorem residual_fee {c : Paint} (h : Trim.Valid G P (marked G) c)
    (cap : Cap G) (b : Bool) :
    fees G P ≤ bill (cut (Trim.side h b) P) P fee28 := by
  have mono : (List.range 14).all (fun i => (List.range (i+1)).all (fun k =>
      decide (fee28 k ≤ fee28 i))) = true := by decide +kernel
  unfold fees bill
  apply Exterior41.total_le
  intro x
  by_cases hx : P x
  · rw [keep,keep,if_pos hx,if_pos hx]
    have hi := Weighted27.Ramsey.deg_upper (Trim.ok h b).triangleFree
      (fromComparison cap (Trim.ok h b)) x
    have le : into (Trim.bare G) P x ≤ into (cut (Trim.side h b) P) P x :=
      count_mono fun _ e => ⟨e.1, .inl e.2, hx, e.1⟩
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp mono _
      (List.mem_range.mpr (by omega))) _ (List.mem_range.mpr (by omega)))
  simp [keep,hx]

theorem weighted_terminal (_k : K4Free G) (cap : Cap G)
    (nine : Selection32.Nine34) (ten : Ten) {j : Nat}
    (sz : count P + j = 67) (lim : j ≤ 12) (c : Colourable (inherited G P)) :
    (val weightedBounds j : Int) ≤ 29 * residual G P - fees G P := by
  obtain ⟨_,good⟩ := c
  have h := Trim.untrimmed good
  have side (b : Bool) :
      (val weightedBounds j : Int) + fees G P ≤ 58 * mass (cut (Trim.side h b) P) P P :=
    Int.le_trans (Int.add_le_add_left (residual_fee h cap b) _)
      (weighted_side nine ten cap (Trim.ok h b) sz (by omega))
  have := side true
  have := side false
  have := Trim.side_mass h
  unfold residual
  omega

end Erdos151.Order67.Master
