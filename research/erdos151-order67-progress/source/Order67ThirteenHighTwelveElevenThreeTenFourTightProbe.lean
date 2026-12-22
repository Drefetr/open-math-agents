import Order67ThirteenHighTwelveElevenThreeTenFourCommonProbe

/-! A tight local ten spends all its excess at the retained probe. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
/-- With at most 39 high-grade units and eight contacts to the probe, the
local-ten packing bound leaves no excess at any other vertex. -/
theorem rank_twelve_local_ten_high_sum_39_excess_only_at_probe
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {z : Fin 67}
    (c : ManyHigh.Context G H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI10 : I.card = 10) (hWidth : (I ∩ H).card = 4)
    (hHigh : (∑ x ∈ I ∩ H, bareDegree G x) ≤ 39)
    (hzLow : 0 < bareContacts G (I \ H) z) (hz8 : 8 ≤ bareContacts G I z) :
    ∀ y ∉ I, y ≠ z → bareContacts G I y ≤ 2 := by
  have hzI := omitted_of_positive_low_contacts (H := H) hI hzLow
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  intro y hyI hyz
  have hPair : ({z,y} : Finset (Fin 67)) ⊆ univ \ I := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_sdiff.mpr ⟨mem_univ _, hzI⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, hyI⟩
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({z,y} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2) hPair (fun _ _ _ => Nat.zero_le _)
  simp [hyz.symm] at hEx
  omega

#print axioms rank_twelve_local_ten_high_sum_39_excess_only_at_probe
end Erdos151.Order67
