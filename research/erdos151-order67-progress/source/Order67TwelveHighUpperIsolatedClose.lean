import Order67TwelveHighUpperSmallIsolation
import Order67TwelveHighUpperPrivateHolders

/-! The isolated six-, seven-, and eight-member classes have a common private-slot contradiction. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective rankFloor)
open ManyHigh (markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.isolated_marked_supply_budget (c : Context G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hIso : EightSpokesIsolated G H)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) (huI : u ∉ I) :
    effective G I + bareContacts G (I \ H) u ≤ 5 * I.card + 3 * (I ∩ eightSpokeHighs G H).card +
      4 * (I ∩ (H \ eightSpokeHighs G H)).card + 2 + spokeDeficitSeven G H I := by
  let A := eightSpokeHighs G H
  let K := I ∩ A
  let D := I ∩ (H \ A)
  let S := I ∩ H
  let U := (H \ I).erase u
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨eight_spoke_highs_subset hu, huI⟩
  have hKSub : K ⊆ S := inter_subset_inter Subset.rfl eight_spoke_highs_subset
  have hSD : S \ K = D := by
    ext v
    simp only [S, K, D, mem_sdiff, mem_inter]
    tauto
  have hDDef : (∑ v ∈ D, (7 - spokes G H v)) = spokeDeficitSeven G H I := by
    unfold spokeDeficitSeven
    apply sum_subset (inter_subset_inter Subset.rfl sdiff_subset)
    intro v hv hOut
    have hvA : v ∈ A := by
      by_contra hNot
      exact hOut (mem_inter.mpr ⟨(mem_inter.mp hv).1, mem_sdiff.mpr ⟨(mem_inter.mp hv).2, hNot⟩⟩)
    simp [(mem_filter.mp hvA).2]
  have hZero (v : Fin 67) (hv : v ∈ K) : bareContacts G U v = 0 := by
    change (U.filter (Bare G v)).card = 0
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw hvw
    exact hIso v (mem_inter.mp hv).2 w (mem_sdiff.mp (mem_of_mem_erase hw)).1 hvw.1
  have hKZero := sum_eq_zero (s := K) hZero
  have hSplit := sum_sdiff (f := fun v => bareContacts G U v) hKSub
  rw [hSD, hKZero, add_zero] at hSplit
  have hEach (v : Fin 67) (hv : v ∈ D) : bareContacts G U v ≤ 2 + 2 * (7 - spokes G H v) :=
    (card_le_card (filter_subset_filter _ ((erase_subset _ _).trans sdiff_subset))).trans
      (c.non_eight_bare_high_cap hSix (mem_inter.mp hv).2)
  have hSupply := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hDDef] at hSupply
  have hDemand := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S U
  rw [sum_bareContacts_comm U S, ← hSplit] at hDemand
  change (∑ v ∈ D, bareContacts G U v) + markedShortage G H I u = _ at hDemand
  have hMark := c.refined_marked_budget_with_shortage hI huOut
  change _ ≤ 5 * I.card + 24 + K.card at hMark
  have hPart := (isolated_cut_counts hu huI).1
  change K.card + D.card = S.card at hPart
  have hU := card_erase_add_one huOut
  change U.card + 1 = (H \ I).card at hU
  have hH := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hH
  change (H \ I).card + S.card = 12 at hH
  change effective G I + bareContacts G (I \ H) u ≤ 5 * I.card + 3 * K.card +
    4 * D.card + 2 + spokeDeficitSeven G H I
  omega

private theorem small_isolated_row_exception {n r k s y a d : ℕ}
    (hN : 9 ≤ n) (hMax : n ≤ 13) (hA : 6 ≤ a) (hA8 : a ≤ 8)
    (hOthers : y + s + a = 12) (hK : k + 1 ≤ a) (hWidth : k + s ≤ 2 * (n - 9) + 1)
    (hQ : 16 - n ≤ r)
    (hCap : rankFloor n + r + d ≤ 5 * n + 3 * k + 2 * s + 2 + y * min 2 s) :
    n = 12 ∧ k = 5 ∧ s = 2 ∧ a = 6 ∧ d ≤ 1 := by
  have hS : s ≤ 6 := by omega
  interval_cases n <;> interval_cases s <;> simp [rankFloor] at hCap <;> omega

open Classical in
theorem Context.no_local_isolated_near_row (c : Context G H) (hIso : EightSpokesIsolated G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hEight : (eightSpokeHighs G H).card ≤ 8)
    {I : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hMin : 9 ≤ I.card) (hWidth : (I ∩ H).card ≤ 2 * (I.card - 9) + 1)
    (hQ : 16 - I.card ≤ bareContacts G (I \ H) u) : False := by
  let A := eightSpokeHighs G H
  let k := (I ∩ A).card
  let s := (I ∩ (H \ A)).card
  let y := ((H \ I) \ A).card
  have hMax := hI.card_le_indepNum.trans c.alpha
  have huI := omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  obtain ⟨hPart, hOthers, hK⟩ := isolated_cut_counts hu huI
  change k + s = (I ∩ H).card at hPart
  change y + s = H.card - A.card at hOthers
  change k + 1 ≤ A.card at hK
  have hAH : A ⊆ H := eight_spoke_highs_subset
  have hA12 : A.card ≤ 12 := (card_le_card hAH).trans_eq c.twelve
  have hSum : y + s + A.card = 12 := by rw [c.twelve] at hOthers; omega
  have hFloor := c.local_rank_floor hI hLocal hMin hMax
  have hMark := c.isolated_marked_budget hIso hI hu huI
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I ≤
    5 * I.card + 3 * k + 2 * s + 2 + y * min 2 s at hMark
  obtain ⟨hI12, hk5, hs2, _, hSmall⟩ := small_isolated_row_exception
    (d := spokeDeficitSeven G H I) hMin hMax hSix hEight hSum hK
    (by omega : k + s ≤ 2 * (I.card - 9) + 1) hQ (by omega)
  have hSupply := c.isolated_marked_supply_budget hSix hIso hI hu huI
  change effective G I + bareContacts G (I \ H) u ≤
    5 * I.card + 3 * k + 4 * s + 2 + spokeDeficitSeven G H I at hSupply
  simp [rankFloor, hI12] at hFloor
  omega

open Classical in
theorem Context.no_isolated_near_row (c : Context G H) (hIso : EightSpokesIsolated G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hEight : (eightSpokeHighs G H).card ≤ 8)
    {J : Finset (Fin 67)} {u : Fin 67} (hu : u ∈ eightSpokeHighs G H) (hJ : G.IsIndepSet J)
    (hJMin : 9 ≤ J.card) (hWidth : (J ∩ H).card ≤ 2 * (J.card - 9) + 1)
    (hRetain : 16 - J.card ≤ bareContacts G (J \ H) u) : False := by
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hJ
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain
  have hGain := enlargement_chain_high_count (H := H) hChain
  let R := (J \ H).filter (Bare G u)
  have hOld : R \ I ⊆ J \ I := fun v hv =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hv).1).1).1, (mem_sdiff.mp hv).2⟩
  have hRDrop := (card_le_card hOld).trans hLost
  have hRCut := card_sdiff_add_card_inter R I
  change 16 - J.card ≤ R.card at hRetain
  have hNew : R ∩ I ⊆ (I \ H).filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
      (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hv).1).1).2⟩, (mem_filter.mp (mem_inter.mp hv).1).2⟩
  have hCount := card_le_card hNew
  change (R ∩ I).card ≤ bareContacts G (I \ H) u at hCount
  exact c.no_local_isolated_near_row hIso hSix hEight hu hI hLocal (by omega) (by omega) (by omega)

open Classical in
theorem Context.impossible_of_isolated_six_to_eight (c : Context G H) (hIso : EightSpokesIsolated G H)
    (hSix : 6 ≤ (eightSpokeHighs G H).card) (hEight : (eightSpokeHighs G H).card ≤ 8) : False := by
  let A := eightSpokeHighs G H
  change 6 ≤ A.card at hSix
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨huH, hu8⟩ := mem_filter.mp hu
  let C := (lows H).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hAH : A ⊆ H := eight_spoke_highs_subset
  have hOther : (H \ A).card ≤ 6 := by rw [card_sdiff_of_subset hAH, c.twelve]; omega
  have hPure (v : Fin 67) (hv : v ∈ A) (x : Fin 67) (hx : x ∈ lows H) (hvx : G.Adj v x) : Bare G v x := by
    obtain ⟨hvH, hv8⟩ := mem_filter.mp hv
    exact c.eight_spoke_low_neighbors_bare hSix hvH hv8 hx hvx
  have hCenter (v : Fin 67) (hv : v ∈ C) : G.Adj u v := (mem_filter.mp hv).2.1
  have hRetained (J : Finset (Fin 67)) : (C ∩ J).card ≤ bareContacts G (J \ H) u := by
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2, (mem_sdiff.mp (hCL (mem_inter.mp hv).1)).2⟩,
      (mem_filter.mp (mem_inter.mp hv).1).2⟩
  refine retained_private_holder_contradiction c.many.fourFree hC hC8 hCL hAH hOther hIso hPure
    (fun v _ => c.degree_le_thirteen v) huH hCenter ?_ ?_
  · intro J hJ hJ9 hWidth hKeep
    have hCount := hRetained J
    exact c.no_isolated_near_row hIso hSix hEight hu hJ (by omega) (by omega) (by omega)
  · intro J hJ hJ10 hWidth hKeep
    have hCount := hRetained J
    exact c.no_isolated_near_row hIso hSix hEight hu hJ (by omega) (by omega) (by omega)

#print axioms Context.impossible_of_isolated_six_to_eight

end Erdos151.Order67.TwelveHighUpper
