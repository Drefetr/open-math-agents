import Order67ThirteenHighElevenInitialGrades

/-! Raw saturation in a narrow local ten-set retaining seven spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_narrow_local_ten_saturated
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hLocal : OrdinaryLocal G I)
    (hWidth : (I ∩ H).card ≤ 3) (hRet : 7 ≤ bareContacts G (I \ H) u) :
    (I ∩ H).card = 3 ∧ bareContacts G I u = 7 ∧
      ∀ v ∈ I ∩ H, bareDegree G v = 11 := by
  classical
  let S := I ∩ H
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 5 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hEach : ∀ v ∈ S, bareDegree G v ≤ 11 := by
    intro v hv
    exact (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change S.card ≤ 3 at hWidth
  have hThree : S.card = 3 := by omega
  have hSum : (∑ v ∈ S, bareDegree G v) = 33 := by omega
  have hAll11 : ∀ v ∈ S, bareDegree G v = 11 := by
    intro v hv
    have hDef : (∑ x ∈ S, (11 - bareDegree G x)) = 0 := by
      have hSumEq : (∑ x ∈ S, (bareDegree G x + (11 - bareDegree G x))) = S.card * 11 := by
        calc
          _ = ∑ _x ∈ S, (11 : ℕ) := by
            apply sum_congr rfl
            intro x hx
            have h := hEach x hx
            omega
          _ = _ := by simp
      rw [sum_add_distrib, hSum, hThree] at hSumEq
      omega
    have hTerm := single_le_sum (s := S) (f := fun x => 11 - bareDegree G x)
      (fun _ _ => Nat.zero_le _) hv
    have hCap := hEach v hv
    omega
  have hAll7 : bareContacts G I u = 7 := by
    have he := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huI⟩)
    omega
  exact ⟨hThree,hAll7,hAll11⟩

#print axioms rank_eleven_narrow_local_ten_saturated
end Erdos151.Order67
