import Order67ThirteenHighTwelveNoEightThreePNoSelectedExteriorTen

/-! Omitted-class count from the maximum-set deficit and shortage budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_three_p_maximum_omitted_at_most_one
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (huT : u ∈ T) (huI : u ∉ I)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hSelected : I ∩ T = ∅)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2) :
    ((H \ T) \ I).card ≤ 1 := by
  let S := I ∩ H
  let U := H \ T
  let O := U \ I
  let W := I ∩ U
  let Q := I ∩ T
  let D := ∑ z ∈ S, (7 - spokes G H z)
  have huH := hTH huT
  have hCost : ∀ z ∈ I ∩ U, bareContacts G U z ≤ 7 - spokes G H z := by
    intro z hz
    have hzI := (mem_inter.mp hz).1
    have hzU := (mem_inter.mp hz).2
    have hzH := (mem_sdiff.mp hzU).1
    have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    have hb9 : bareDegree G z ≤ 9 := by
      by_contra! hn
      have he : bareDegree G z = 10 := by omega
      exact (rank_twelve_three_p_no_selected_exterior_ten c hH hAlpha hSpokes
        hTH huT huI hCross hI hI12 hSelected hzU he) hzI
    have hPart := bareContacts_partition (G := G) (I := H) (H := T) z
    rw [inter_eq_right.mpr hTH] at hPart
    change bareContacts G U z + bareContacts G T z = bareContacts G H z at hPart
    have hzCross := hCross z hzU
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) z).1
    have hHigh : bareContacts G H z = (ManyHigh.bareRow G z ∩ H).card := by
      unfold bareContacts ManyHigh.bareRow
      congr 1
      ext w
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      tauto
    have hs := hSpokes z hzH
    omega
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ huH, huI ⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H I = S.card + D := by
    unfold spokeDeficit
    change (∑ z ∈ S, (8 - spokes G H z)) = _
    calc
      _ = ∑ z ∈ S, (1 + (7 - spokes G H z)) := by
        apply sum_congr rfl
        intro z hz
        have hs := hSpokes z (mem_inter.mp hz).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp [D]
  rw [hDef, hI12, hH] at hBudget
  have hBudget2 : D + markedShortage G H I u ≤ 2 := by omega
  have hOSub : O ⊆ (H \ I).erase u := by
    intro z hz
    have hzU := (mem_sdiff.mp hz).1
    have hzI := (mem_sdiff.mp hz).2
    have hzH := (mem_sdiff.mp hzU).1
    have hzT := (mem_sdiff.mp hzU).2
    have hzu : z ≠ u := by intro he; subst z; exact hzT huT
    exact mem_erase.mpr ⟨ hzu, mem_sdiff.mpr ⟨ hzH, hzI ⟩ ⟩
  have hShort := sum_le_sum_of_subset_of_nonneg (s := O) (t := (H \ I).erase u)
    (f := fun z => 2 - bareContacts G S z) hOSub (by intros; omega)
  change (∑ z ∈ O, (2 - bareContacts G S z)) ≤ markedShortage G H I u at hShort
  have hRsub : W ⊆ S := by
    intro z hz
    exact mem_inter.mpr ⟨ (mem_inter.mp hz).1, (mem_sdiff.mp (mem_inter.mp hz).2).1 ⟩
  have hDsub := sum_le_sum_of_subset_of_nonneg (s := W) (t := S)
    (f := fun z => 7 - spokes G H z) hRsub (by intros; omega)
  have hSupply : (∑ z ∈ W, bareContacts G O z) ≤ D := by
    have heach : ∀ z ∈ W, bareContacts G O z ≤ 7 - spokes G H z := by
      intro z hz
      have hsub : O ⊆ U := sdiff_subset
      have hc := card_le_card (filter_subset_filter (Bare G z) hsub)
      change bareContacts G O z ≤ bareContacts G U z at hc
      have hcost := hCost z hz
      change bareContacts G U z ≤ 7 - spokes G H z at hcost
      omega
    have hs := sum_le_sum heach
    change (∑ z ∈ W, (7 - spokes G H z)) ≤ D at hDsub
    omega
  have hOsub : O ⊆ U := sdiff_subset
  have hAnchor : (∑ z ∈ Q, bareContacts G O z) = 0 := by
    change (∑ z ∈ I ∩ T, bareContacts G O z) = 0
    rw [hSelected]
    simp
  have hSR : S \ T = W := by ext z; simp [S, W, U, and_assoc, and_left_comm, and_comm]
  have hSQ : S ∩ T = Q := by
    ext z
    simp only [S, Q, mem_inter]
    constructor
    . intro hz; exact ⟨hz.1.1, hz.2⟩
    . intro hz; exact ⟨⟨hz.1, hTH hz.2⟩, hz.2⟩
  have hSplit : ∀ z, bareContacts G S z = bareContacts G W z + bareContacts G Q z := by
    intro z
    have hp := bareContacts_partition (G := G) (I := S) (H := T) z
    rw [hSR, hSQ] at hp
    exact hp.symm
  have hSumSplit : (∑ z ∈ O, bareContacts G S z) =
      (∑ z ∈ W, bareContacts G O z) + (∑ z ∈ Q, bareContacts G O z) := by
    calc
      _ = ∑ z ∈ O, (bareContacts G W z + bareContacts G Q z) := sum_congr rfl (fun z _ => hSplit z)
      _ = (∑ z ∈ O, bareContacts G W z) + (∑ z ∈ O, bareContacts G Q z) := sum_add_distrib
      _ = _ := by rw [sum_bareContacts_comm O W, sum_bareContacts_comm O Q]
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S O
  rw [hSumSplit] at hDemand
  change O.card ≤ 1
  omega

#print axioms rank_twelve_three_p_maximum_omitted_at_most_one
end Erdos151.Order67
