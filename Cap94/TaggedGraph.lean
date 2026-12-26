import Cap94.TaggedStep
import Cap94.TaggedData
import GeneralCap15Endpoint

/-!
# The nine comparison certificates

Use the established unconditional edge floors. The short tables
are checked against the source values on every reachable order,
including non-neighbourhoods of vertices of degree zero.
-/

namespace Erdos151.GeneralLower.PaidDeletion.Tagged

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
noncomputable section

variable {n C m : ℕ} {P S T : Finset (Fin n)} {F : SimpleGraph (Fin n)} {x : Fin n}


open private restrict_floor_bound from GeneralLower
open Erdos151.Order67.ComparisonFloors

theorem from_floor {f : Seed} {t : ℕ}
    (correct : f C m = (t : ℤ))
    (floor : GeneralAllowance.ComparisonEdgeFloor (N := n) C m t) : FloorAt n f C m := by
  intro F P hp tf cap
  have b := restrict_floor_bound (F := F) floor hp tf cap
  rw [Lower,hp,correct,restrict_edge_mass]
  omega

set_option maxRecDepth 10000 in
theorem seeds_agree :
    ((List.range 54).all fun i =>
      decide (seeds 12 (40+i) = (val core12 (min (40+i) 67) : ℤ))) = true ∧
    ((List.range 40).all fun i =>
      decide (seeds 13 (54+i) = (CoreBand.core13Floor (54+i) : ℤ))) = true ∧
    ((List.range 25).all fun i =>
      decide (seeds 14 (69+i) = (Direct15.child14 (69+i) : ℤ))) = true ∧
    ((List.range 9).all fun i =>
      decide (seeds 15 (85+i) = (Direct15.edgeBound (85+i) : ℤ))) = true := by
  decide +kernel

theorem seed12 (lo : 40 ≤ m) (hi : m ≤ 93) : FloorAt n seeds 12 m := by
  have h := of_decide_eq_true
    (List.all_eq_true.mp seeds_agree.1 (m-40) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le lo] at h
  apply from_floor h
  exact comparisonEdgeFloor_lift_order (min_le_left m 67)
    (GeneralAllowance.ComparisonEdgeFloor.relabel
      (comparisonEdgeFloor_at_67 (validCore12 (min m 67))) (min_le_right m 67))

theorem seed13 (lo : 54 ≤ m) (hi : m ≤ 93) : FloorAt n seeds 13 m := by
  have h := of_decide_eq_true
    (List.all_eq_true.mp seeds_agree.2.1 (m-54) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le lo] at h
  exact from_floor h (CoreBand.core13Floor_valid _)

theorem seed14 (lo : 69 ≤ m) (hi : m ≤ 93) : FloorAt n seeds 14 m := by
  have h := of_decide_eq_true
    (List.all_eq_true.mp seeds_agree.2.2.1 (m-69) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le lo] at h
  exact from_floor h (Direct15.child14_valid lo)

theorem seed15 (lo : 85 ≤ m) (hi : m ≤ 93) : FloorAt n seeds 15 m := by
  have h := of_decide_eq_true
    (List.all_eq_true.mp seeds_agree.2.2.2 (m-85) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le lo] at h
  exact from_floor h (Direct15.terminal_floor lo)

theorem all_trees {k : ℕ} (short : k ≤ 8) : valid seeds (93-k) (tree k) = true := by
  interval_cases k
  · exact tree0_valid
  · exact tree1_valid
  · exact tree2_valid
  · exact tree3_valid
  · exact tree4_valid
  · exact tree5_valid
  · exact tree6_valid
  · exact tree7_valid
  · exact tree8_valid

theorem comparison_94 {k : ℕ} (short : k ≤ 8) (tf : F.CliqueFree 3)
    (size : P.card = 93-k) (cap : Bounded F P 15) (sub : S ⊆ P) :
    Holds (tree k).root F P S :=
  (three_levels (n := n) (all_trees short) (seed15 (by omega) (by omega))
    (fun _ _ => seed14 (by omega) (by omega)) (fun _ _ => seed13 (by omega) (by omega))
    (fun _ _ => seed12 (by omega) (by omega)) F P S size tf cap sub).1

end
end Erdos151.GeneralLower.PaidDeletion.Tagged
