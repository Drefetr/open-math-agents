import order67_lean.master.SmallBase
import order67_lean.selection32.ReducedFloors
import order67_lean.comparisonfloors.Terminal

/-! The two short weighted comparisons at 29 highs. Each painted side
contains every surviving bare edge. Round the order-65 inequality for
each side separately before adding the two estimates. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices ComparisonFloors
variable {G : Host} {P : Set67}

private theorem small_side (nine : Selection32.Nine34) (ten : Ten)
    (cap : Cap G) {F : Host} (ok : ComparisonOK G P F)
    {j : Nat} (sz : count P + j = 67) (lo : 1 ≤ j) (hi : j ≤ 2) :
    (if j = 1 then (33660 : Int) else 32210) + bill F P smallFee29 ≤ 52 * mass F P P := by
  have prev := Selection32.validReduced12 nine ten
  split
  · have chk : price 12 66 Selection32.reduced12 smallFee29 52 1 1 510 = true := by
      decide +kernel
    have := weighted prev ok.triangleFree (fromComparison cap ok)
      (show count P = 66 by omega) (by decide : (0 : Int) ≤ 1) chk
    omega
  · have chk : price 12 65 Selection32.reduced12 smallFee29 52 52 51 25272 = true := by
      decide +kernel
    have := weighted prev ok.triangleFree (fromComparison cap ok)
      (show count P = 65 by omega) (by decide : (0 : Int) ≤ 52) chk
    omega

private theorem small_residual_fee {c : Paint} (h : Trim.Valid G P (marked G) c)
    (cap : Cap G) (b : Bool) :
    fees29 G P ≤ bill (cut (Trim.side h b) P) P smallFee29 := by
  have mono : (List.range 14).all (fun i => (List.range (i+1)).all (fun k =>
      decide (smallFee29 k ≤ smallFee29 i))) = true := by decide +kernel
  unfold fees29 bill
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

theorem small_terminal (cap : Cap G) (nine : Selection32.Nine34) (ten : Ten)
    {j : Nat} (sz : count P + j = 67) (lo : 1 ≤ j) (hi : j ≤ 2)
    (c : Colourable (inherited G P)) :
    (if j = 1 then (67320 : Int) else 64420) ≤ 52 * residual G P - 2 * fees29 G P := by
  obtain ⟨_,good⟩ := c
  have h := Trim.untrimmed good
  have side (b : Bool) : (if j = 1 then (33660 : Int) else 32210) + fees29 G P ≤
      52 * mass (cut (Trim.side h b) P) P P :=
    Int.le_trans (Int.add_le_add_left (small_residual_fee h cap b) _)
      (small_side nine ten cap (Trim.ok h b) sz lo hi)
  have a := side true
  have b := side false
  have := Trim.side_mass h
  unfold residual
  by_cases e : j = 1 <;> simp only [e,if_true,if_false] at a b ⊢ <;> omega

end Erdos151.Order67.Master
