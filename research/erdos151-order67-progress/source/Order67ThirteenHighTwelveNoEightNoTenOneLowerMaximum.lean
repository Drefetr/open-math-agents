import Order67ThirteenHighTwelveNoEightNoTenOneLowerMaxBudget

/-! The lower high is omitted by every maximum twelve-set, and at least four (9,6) highs remain. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_maximum
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ v ∈ H, v ≠ u → bareDegree G v = 9)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    u ∉ I ∧ (I ∩ H).card = 6 ∧
      (∀ l ∈ I \ H, bareContacts G (H.erase u) l = 0) ∧
      4 ≤ (H.filter (Bare G u)).card := by
  let P := H.erase u
  let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
  let M := H.filter (Bare G u)
  let L := I \ H
  let S := I ∩ H
  have hP12 : P.card = 12 := by rw [show P = H.erase u from rfl, card_erase_of_mem huH, hH]
  have hLSub : L ⊆ lows H := fun l hl => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hl).2⟩
  obtain ⟨hAM12, hSpSum, hMCap⟩ :=
    rank_twelve_no_eight_no_ten_one_lower_spoke_sets ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  change A.card + M.card = 12 at hAM12
  change (∑ v ∈ P, spokes G H v) + M.card = 84 at hSpSum
  change M.card ≤ 7 - spokes G H u + 1 at hMCap
  have hEx := rank_twelve_no_eight_no_ten_one_lower_exclusive_count ctx hH hAlpha hSp hB huH hu8
  change 5 * A.card ≤ ((lows H).filter (fun l => bareContacts G P l = 1)).card at hEx
  have hInitial := thirteen_high_relative_exclusive_incidence_cap (G := G) (P := P) ctx hH
    (empty_subset _) (by simp)
  rw [card_empty] at hInitial
  have hM3 : 3 ≤ M.card := by omega
  have hRegular := rank_twelve_no_eight_no_ten_one_lower_regular ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCard : L.card + S.card = 12 := (card_sdiff_add_card_inter I H).trans hI12
  have hUpper := independent_bare_sum_high_low_cap ctx.lowGrade (I := I) (r := 9)
    (fun v hv => hB v (mem_inter.mp hv).2)
  change (∑ v ∈ I, bareDegree G v) ≤ 5 * L.card + 9 * S.card at hUpper
  have huI : u ∉ I := by
    intro huI
    have huS : u ∈ S := mem_inter.mpr ⟨huI, huH⟩
    have hEraseSub : S.erase u ⊆ P := fun v hv =>
      mem_erase.mpr ⟨(mem_erase.mp hv).1, (mem_inter.mp (mem_of_mem_erase hv)).2⟩
    have hInd : G.IsIndepSet (↑(S.erase u) : Set _) :=
      hI.mono (coe_subset.mpr ((erase_subset _ _).trans inter_subset_left))
    have hWidth := (rank_twelve_regular_high_support_cap hP12 hRegular hEraseSub hInd).1
    rw [card_erase_of_mem huS] at hWidth
    have hSPart := sum_erase_add S (bareDegree G) huS
    have hEraseCap := sum_le_sum (s := S.erase u)
      (fun v hv => hB v (mem_inter.mp (mem_of_mem_erase hv)).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem huS] at hEraseCap
    have hLow := sum_le_sum (s := L) (fun l hl => ctx.lowGrade l (mem_sdiff.mp hl).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hPart := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
    rw [show I \ S = L from sdiff_inter_self_left I H] at hPart
    have hS7 : S.card = 7 := by omega
    have hL5 : L.card = 5 := by omega
    have hBudget := rank_twelve_no_eight_maximum_low_contact_budget ctx hH hAlpha hSp hI hI12
    change (∑ v ∈ S, (7 - spokes G H v)) + ∑ v ∈ H \ I, bareContacts G L v ≤ 2 at hBudget
    have huCost := single_le_sum (s := S) (f := fun v => 7 - spokes G H v)
      (fun _ _ => Nat.zero_le _) huS
    have hZero (l : Fin 67) (hl : l ∈ L) : bareContacts G P l = 0 := by
      by_contra! hp
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (P.filter (Bare G l)).card from Nat.pos_of_ne_zero hp)
      obtain ⟨hvP, hlv⟩ := mem_filter.mp hv
      have hvH := mem_of_mem_erase hvP
      have hvI : v ∉ I := fun hvI => hI (mem_sdiff.mp hl).1 hvI hlv.1.ne hlv.1
      have hvPos : 0 < bareContacts G L v := card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, flipBare hlv⟩⟩
      have hvSum := single_le_sum (s := H \ I) (f := fun v => bareContacts G L v)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hvH, hvI⟩)
      omega
    have hCap := thirteen_high_relative_exclusive_incidence_cap ctx hH hLSub hZero
    rw [hL5] at hCap
    omega
  have hSP : S ⊆ P := fun v hv =>
    mem_erase.mpr ⟨fun he => huI (he ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  obtain ⟨hWidth, hCols⟩ := rank_twelve_regular_high_support_cap hP12 hRegular hSP
    (hI.mono (coe_subset.mpr (show S ⊆ I from inter_subset_left)))
  have hS6 : S.card = 6 := by omega
  have hL6 : L.card = 6 := by omega
  have hExZero : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 0 := by omega
  have hZero (l : Fin 67) (hl : l ∈ L) : bareContacts G P l = 0 := by
    by_contra! hn
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (P.filter (Bare G l)).card from Nat.pos_of_ne_zero hn)
    obtain ⟨hvP, hlv⟩ := mem_filter.mp hv
    have hvH := mem_of_mem_erase hvP
    have hvI : v ∉ I := fun hvI => hI (mem_sdiff.mp hl).1 hvI hlv.1.ne hlv.1
    have hvS : v ∉ S := fun h => hvI (mem_inter.mp h).1
    have h2 := hCols hS6 v (mem_sdiff.mpr ⟨hvP, hvS⟩)
    change bareContacts G S v = 2 at h2
    have hExV := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    have hPart := bareContacts_partition (G := G) (I := I) (H := H) v
    change bareContacts G L v + bareContacts G S v = _ at hPart
    have hPos : 0 < bareContacts G L v := card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, flipBare hlv⟩⟩
    omega
  have hCap := thirteen_high_relative_exclusive_incidence_cap ctx hH hLSub hZero
  rw [hL6] at hCap
  have hM4 : 4 ≤ M.card := by omega
  exact ⟨huI, hS6, hZero, hM4⟩

#print axioms rank_twelve_no_eight_no_ten_one_lower_maximum
end Erdos151.Order67
