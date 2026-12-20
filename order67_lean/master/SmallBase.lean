import order67_lean.master.FeeStep

/-! Residual bare degrees retain their original edge labels. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices LiveDeletion
open WitnessCore (live)

/-- Supporting fee for the last two comparison orders. -/
def smallFee29 (b : Nat) : Int :=
  if b ≤ 10 then 0 else if b = 11 then 4 else if b = 12 then 12 else 20

noncomputable def fees29 (G : Host) (P : Set67) : Int :=
  Exterior41.total fun v => keep (P v) (smallFee29 (into (Trim.bare G) P v))

noncomputable def smallPotential (G : Host) (P : Set67) : Int :=
  52 * residual G P - 2 * fees29 G P

theorem fees29_root (G : Host) :
    fees29 G (fun _ => True) = Exterior41.total (fun v => smallFee29 (bareDegree G v)) := by
  apply total_congr
  intro v
  simp [keep,into,Trim.bare,bareDegree]

private theorem fee_jump {i : Nat} (hi : i < 13) : smallFee29 (i+1) - smallFee29 i ≤ 8 := by
  have check : (List.range 13).all (fun j =>
      decide (smallFee29 (j+1) - smallFee29 j ≤ 8)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check i (List.mem_range.mpr hi))

theorem fee_step29 {G : Host} {P : Set67} {x : V}
    (k : K4Free G) (cap : Cap G) (hx : live G P x) :
    fees29 G P - fees29 G (erase P x) ≤ 8 * (into (Trim.bare G) P x : Int) := by
  apply fee_change k cap hx smallFee29 8 _ fee_jump
  intro i hi
  unfold smallFee29
  rw [if_pos (by omega)]

end Erdos151.Order67.Master
