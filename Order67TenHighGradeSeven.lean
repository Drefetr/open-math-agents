import Order67TenHighTwelveInitial

/-! The floor-52 argument after grade-seven highs lose their low-spoke types. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem nine_excess_le_two_of_three_spoke_grade_seven_of_at_most_eleven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card ≤ 11) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
    (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 2 := by
  by_contra! hExcess
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 7
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := card_sdiff_add_card_inter H I
  rw [inter_comm H I] at hHigh
  rw [hI9] at hPart
  change (I \ H).card + S.card = 9 at hPart
  change (H \ I).card + S.card = H.card at hHigh
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  change 52 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSplit
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hRawGrade : (∑ v ∈ S, bareDegree G v) ≤ 6 * S.card + T.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v ≤ 6 + if bareDegree G v = 7 then 1 else 0 := by
      have := hGrade v (mem_inter.mp hv).2
      split <;> omega
    have hCap := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hCap
    simpa [T, Nat.mul_comm] using hCap
  have hSpokesGrade : (∑ v ∈ S, spokes G H v) + 3 * T.card ≤ 6 * S.card := by
    have hAt (v : Fin 67) (hv : v ∈ S) :
        spokes G H v + (if bareDegree G v = 7 then 3 else 0) ≤ 6 := by
      split
      · have := hSeven v (mem_inter.mp hv).2 (by assumption)
        omega
      · have := hSpoke v (mem_inter.mp hv).2
        omega
    have hCap := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hCap
    simpa [T, Nat.mul_comm] using hCap
  have hPack := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card + (∑ v ∈ S, spokes G H v) +
    2 * (H \ I).card at hPack
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hvS, hv7⟩ := mem_filter.mp hv
  have hvH := (mem_inter.mp hvS).2
  have hVSpoke := hSeven v hvH hv7
  have hVSplit := bare_grade_spoke_partition (G := G) (H := H) v
  have hBareOut : H.filter (Bare G v) ⊆ H \ I := by
    intro w hw
    obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨hwH, fun hwI => hI (mem_inter.mp hvS).1 hwI hvw.1.ne hvw.1⟩
  have hCount := card_le_card hBareOut
  change bareContacts G H v ≤ (H \ I).card at hCount
  omega

open Classical in
theorem grade_seven_impossible_of_nine_excess_le_two
    (hG : G.CliqueFree 4) (hDegree : ∀ v, G.degree v ≤ 13)
    (hAlpha : G.indepNum = 9)
    (hExcess : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 2)
    {u : Fin 67} (hu7 : bareDegree G u = 7) : False := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB7 : B.card = 7 := hu7
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 7 + m := by omega
  obtain ⟨huI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) hG
    hI hLocal (empty_subset _) (by simp) (fun v _ => hDegree v)
  have hI9 : I.card = 9 := by omega
  have hCap := hExcess I hI hI9
  omega

open Classical in
theorem Context.nine_excess_le_two_of_three_spoke_grade_seven (c : Context G H)
    (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
    (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 2 :=
  nine_excess_le_two_of_three_spoke_grade_seven_of_at_most_eleven c.fourFree c.no14
    (by rw [c.ten]; decide) c.lowGrade hAlpha hGrade hSpoke hSeven hI hI9

open Classical in
theorem Context.nine_bare_grade_le_six_of_three_spoke_grade_seven (c : Context G H)
    (hAlpha : G.indepNum = 9)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 6)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 6 := by
  by_contra! hLarge
  have hu7 : bareDegree G u = 7 := by have := hGrade u hu; omega
  exact grade_seven_impossible_of_nine_excess_le_two c.fourFree c.degree hAlpha
    (fun _ hI hI9 => c.nine_excess_le_two_of_three_spoke_grade_seven hAlpha hGrade hSpoke hSeven hI hI9)
    hu7

end

#print axioms nine_excess_le_two_of_three_spoke_grade_seven_of_at_most_eleven
#print axioms Context.nine_bare_grade_le_six_of_three_spoke_grade_seven

end Erdos151.Order67.TenHighThirteen
