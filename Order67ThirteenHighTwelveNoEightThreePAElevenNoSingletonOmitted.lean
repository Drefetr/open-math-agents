import Order67ThirteenHighTwelveNoEightThreePAExceptionFinish

/-! Omitted-class count from the maximum-set deficit and shortage budget. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_three_p_a_eleven_omitted_sharp_no_singleton_supply
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {u a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (huT : u ∈ T) (huI : u ∉ I)
    (haFew : bareContacts G (H \ T) a ≤ 2)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI11 : I.card = 11)
    (hRet : 4 ≤ bareContacts G (I \ H) u)
    (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hCost : ∀ z ∈ I ∩ (H \ T), bareContacts G (H \ T) z ≤ 7 - spokes G H z) :
    ((H \ T) \ I).card ≤ if a ∈ I then 2 else 1 := by
  let S := I ∩ H
  let U := H \ T
  let O := U \ I
  let W := I ∩ U
  let Q := I ∩ T
  let D := ∑ z ∈ S, (7 - spokes G H z)
  have huH := hTH huT
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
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
  rw [hDef, hI11, hH] at hBudget
  have hBudget2 : D + markedShortage G H I u ≤ 3 := by omega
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
  have hQsub : Q ⊆ ({a} : Finset (Fin 67)) := hSelected
  have hAnchorTwo : (∑ z ∈ Q, bareContacts G O z) ≤ 2 := by
    have hsum := sum_le_sum_of_subset_of_nonneg (s := Q) (t := ({a} : Finset (Fin 67)))
      (f := fun z => bareContacts G O z) hQsub (by intros; omega)
    simp only [sum_singleton] at hsum
    have hc := card_le_card (filter_subset_filter (Bare G a) hOsub)
    change bareContacts G O a ≤ bareContacts G U a at hc
    change bareContacts G U a ≤ 2 at haFew
    omega
  have hAnchor : (∑ z ∈ Q, bareContacts G O z) ≤ if a ∈ I then 2 else 0 := by
    by_cases hai : a ∈ I
    . simpa [hai] using hAnchorTwo
    . have hQempty : Q = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hza := hQsub hz
        simp only [mem_singleton] at hza
        subst z
        exact hai (mem_inter.mp hz).1
      simp [hai, hQempty]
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
  change O.card ≤ if a ∈ I then 2 else 1
  by_cases hai : a ∈ I <;> simp only [hai, if_true, if_false] at * <;> omega

#print axioms rank_twelve_three_p_a_eleven_omitted_sharp_no_singleton_supply
end Erdos151.Order67
