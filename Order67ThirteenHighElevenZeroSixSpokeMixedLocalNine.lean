import Order67ThirteenHighElevenZeroSixSpokeBudget

/-! A local mixed-pair nine can only lie on the exact raw floor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)

open Classical in
theorem rank_eleven_grade_nine_near_seven_local_nine_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hI : G.IsIndepSet I) (hLoc : OrdinaryLocal G I) (hI9 : I.card = 9)
    (hu : u ∉ I) (hWidth : (I ∩ H).card ≤ 3) (hRet : 7 ≤ bareContacts G I u) :
    (I ∩ H).card = 3 ∧ (∀ x ∈ I ∩ H, bareDegree G x = 9) ∧
      effective G I = 52 ∧ bareContacts G I u = 7 ∧
      ∀ x ∈ (univ \ I).erase u, bareContacts G I x ≤ 2 := by
  let S := I ∩ H
  let E := ∑ x ∈ univ \ I, (bareContacts G I x - 2)
  have hf : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLoc hI9
  have hB := c.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hB
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + E at hRaw
  have huO : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _,hu⟩
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) huO
  change bareContacts G I u - 2 ≤ E at hEx
  have hHi := sum_le_sum (s := S) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi
  change S.card ≤ 3 at hWidth
  have hS : S.card = 3 := by omega
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x = 9 := by
    have hUp := hGrade x (mem_inter.mp hx).2
    have hR := sum_le_sum (s := S.erase x) (g := fun _ => 9)
      (fun y hy => hGrade y (mem_inter.mp (mem_of_mem_erase hy)).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hS] at hR
    have hJoin := sum_erase_add S (bareDegree G) hx
    omega
  refine ⟨hS,hEach,by omega,by omega,?_⟩
  intro x hx
  have hJoin := sum_erase_add (univ \ I) (fun x => bareContacts G I x - 2) huO
  change _ + (bareContacts G I u - 2) = E at hJoin
  have hPoint := single_le_sum (s := (univ \ I).erase u) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) hx
  omega

#print axioms rank_eleven_grade_nine_near_seven_local_nine_profile
end Erdos151.Order67
