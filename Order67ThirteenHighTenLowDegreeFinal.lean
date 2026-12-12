import Order67ThirteenHighTenJointBounds

/-! The final maximum-ten count once the grade and spoke bounds have fallen. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open scoped Classical

theorem grade_seven_spokes_five_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 7) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 5) : False := by
  obtain ⟨J,hJ⟩ := G.exists_isNIndepSet_indepNum
  have hInd := hJ.1
  have hN : J.card = 10 := hJ.2.trans hAlpha
  have hLoc := ordinary_local_of_maximum_independent hInd hJ.2
  have hf := (local_nine_or_ten_floors ctx hInd hLoc).2 hN
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ y ∈ J, bareDegree G y) = effective G J + ∑ y ∈ univ \ J, (bareContacts G J y - 2) at hRaw
  have hCap := ctx.raw_partition_bound J
  have hPart := card_sdiff_add_card_inter J H
  have hHigh := sum_le_sum (s := J ∩ H) (g := fun _ => 7) (fun y hy => hGrade y (mem_inter.mp hy).2)
  rw [sum_const,smul_eq_mul] at hHigh
  have hWidth : 7 ≤ (J ∩ H).card := by omega
  have hTop := bare_low_budget ctx hH hAlpha hInd hf
  have hBottom := sum_le_sum (s := J ∩ H) (f := fun _ => 2) (g := fun y => 7 - spokes G H y) (fun y hy => by
    have := hSpokes y (mem_inter.mp hy).2
    omega)
  rw [sum_const,smul_eq_mul] at hBottom
  change (J ∩ H).card * 2 ≤ spokeDeficit G H J at hBottom
  omega

#print axioms grade_seven_spokes_five_impossible
end Erdos151.Order67.RankTenJoint
