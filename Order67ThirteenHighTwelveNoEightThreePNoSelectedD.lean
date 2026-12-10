import Order67ThirteenHighTwelveNoEightThreePSelectedDCost

/-! Omitted-class count from the maximum-set deficit and shortage budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_three_p_no_selected_six_anchor
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {u d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (huT : u ∈ T) (huI : u ∉ I)
    (hdT : d ∈ T) (hdI : d ∈ I) (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6)
    (hdMany : 3 ≤ bareContacts G (H \ T) d)
    (hCross : ∀ z ∈ H \ T, bareContacts G T z = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hSelected : I ∩ T ⊆ ({d} : Finset (Fin 67))) : False := by
  let S := I ∩ H
  let U := H \ T
  let O := U \ I
  let W := I ∩ U
  let Q := I ∩ T
  let D := ∑ z ∈ S, (7 - spokes G H z)
  have huH := hTH huT
  have hCost : ∀ z ∈ I ∩ U, bareContacts G U z ≤ 7 - spokes G H z := by
    intro z hz
    exact rank_twelve_three_p_selected_six_exterior_cost c hH hAlpha hSpokes hTH hdT hdI hd6
      (hCross z (mem_inter.mp hz).2) hI hI12 (mem_inter.mp hz).1 (mem_inter.mp hz).2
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
  have hdS : d ∈ S := mem_inter.mpr ⟨hdI, hTH hdT⟩
  have hdW : d ∉ W := by
    intro hdW
    exact (mem_sdiff.mp (mem_inter.mp hdW).2).2 hdT
  have hInsertSub : insert d W ⊆ S := insert_subset hdS hRsub
  have hDsub := sum_le_sum_of_subset_of_nonneg (s := insert d W) (t := S)
    (f := fun z => 7 - spokes G H z) hInsertSub (by intros; omega)
  rw [sum_insert hdW] at hDsub
  have hSupply : (∑ z ∈ W, bareContacts G O z) + 1 ≤ D := by
    have heach : ∀ z ∈ W, bareContacts G O z ≤ 7 - spokes G H z := by
      intro z hz
      have hsub : O ⊆ U := sdiff_subset
      have hc := card_le_card (filter_subset_filter (Bare G z) hsub)
      change bareContacts G O z ≤ bareContacts G U z at hc
      have hcost := hCost z hz
      omega
    have hs := sum_le_sum heach
    change (7 - spokes G H d) + (∑ z ∈ W, (7 - spokes G H z)) ≤ D at hDsub
    omega
  have hOsub : O ⊆ U := sdiff_subset
  have hQsub : Q ⊆ ({d} : Finset (Fin 67)) := hSelected
  have hAnchor : (∑ z ∈ Q, bareContacts G O z) ≤ 3 := by
    have hsum := sum_le_sum_of_subset_of_nonneg (s := Q) (t := ({d} : Finset (Fin 67)))
      (f := fun z => bareContacts G O z) hQsub (by intros; omega)
    simp only [sum_singleton] at hsum
    have hc := card_le_card (filter_subset_filter (Bare G d) hOsub)
    change bareContacts G O d ≤ bareContacts G U d at hc
    have hAll : bareContacts G U d ≤ 3 := by
      have hc := (ManyHigh.bare_row_cut (G := G) (H := H) d).1
      have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes (hTH hdT)
      have hsub := card_le_card (filter_subset_filter (Bare G d) (show U ⊆ H from sdiff_subset))
      change bareContacts G U d ≤ bareContacts G H d at hsub
      have he : bareContacts G H d = (ManyHigh.bareRow G d ∩ H).card := by
        unfold bareContacts ManyHigh.bareRow
        congr 1
        ext z
        simp only [mem_filter, mem_inter, mem_univ, true_and]
        tauto
      omega
    omega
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
  have hO2 : O.card ≤ 2 := by omega
  have hDrow : U.filter (Bare G d) ⊆ O := by
    intro z hz
    have hzU := (mem_filter.mp hz).1
    have hdz := (mem_filter.mp hz).2
    have hzI : z ∉ I := by
      intro hzI
      exact (hI hdI hzI hdz.1.ne) hdz.1
    exact mem_sdiff.mpr ⟨hzU, hzI⟩
  have hc := card_le_card hDrow
  change bareContacts G U d ≤ O.card at hc
  change 3 ≤ bareContacts G U d at hdMany
  omega

#print axioms rank_twelve_three_p_no_selected_six_anchor
end Erdos151.Order67
