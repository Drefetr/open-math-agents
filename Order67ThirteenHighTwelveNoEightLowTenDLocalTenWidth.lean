import Order67ThirteenHighTwelveNoEightLowTenDRowSum

/-! A retained local ten in the low-ten branch has exactly five highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_local_ten_width
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hdH : d ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 5)
    (hRet : 5 ≤ bareContacts G (I \ H) d) (hTotal : 8 ≤ bareContacts G I d) :
    (I ∩ H).card = 5 ∧ bareContacts G (I \ H) d = 5 := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let T := I ∩ H
  have hTypes := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (if x = p then 1 else 0) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    by_cases hxp : x = p
    . subst x; simp [hp10]
    . have hx9 : bareDegree G x = 9 := by
        by_cases hxA : x ∈ A
        . exact (mem_filter.mp hxA).2.1
        . exact (hTypes x (mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, hxA⟩⟩)).1
      simp [hxp, hx9]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hOne : (∑ x ∈ T, if x = p then 1 else 0) ≤ 1 := by
    by_cases hpT : p ∈ T
    . rw [sum_eq_single p]
      . simp
      . intro x hx hxp; simp [hxp]
      . exact fun hn => False.elim (hn hpT)
    . have hZero : (∑ x ∈ T, if x = p then 1 else 0) = 0 := by
        apply sum_eq_zero
        intro x hx
        have hxp : x ≠ p := fun he => hpT (he ▸ hx)
        simp [hxp]
      omega
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hdI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) d)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hdI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hRetCap : bareContacts G (I \ H) d ≤ (I \ H).card := card_filter_le _ _
  change T.card ≤ 5 at hWidth
  change T.card = 5 ∧ _
  omega

#print axioms rank_twelve_no_eight_low_ten_d_local_ten_width
end Erdos151.Order67
