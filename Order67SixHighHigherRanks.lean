import Order67AtMostFourHighVerifiedFloors
import Order67AtMostFiveHighCommon
import Order67SaturatedSwapPairs

/-! Higher ordinary-independence ranks for six high vertices. -/
namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  six : H.card = 6
  highGrade : ∀ v ∈ H, 6 ≤ bareDegree G v
  lowGrade : ∀ v ∉ H, bareDegree G v ≤ 5

abbrev lows (H : Finset (Fin 67)) := univ \ H
abbrev spokes (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) :=
  bareContacts G (lows H) v
abbrev effective (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ v ∈ univ \ I, min (bareContacts G I v) 2

open Classical in
theorem Context.degree (c : Context G H) (v : Fin 67) : G.degree v ≤ 13 := by
  simpa using c.no14 (G.neighborFinset v)
    (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.fourFree v)

theorem Context.low_size (c : Context G H) : (lows H).card = 61 := by
  simp [lows, card_sdiff, c.six]

theorem Context.high_partition (c : Context G H) (I : Finset (Fin 67)) :
    (H \ I).card + (I ∩ H).card = 6 := by
  rw [inter_comm I H, card_sdiff_add_card_inter, c.six]

theorem low_inter_empty {J : Finset (Fin 67)} (hJ : J ⊆ lows H) : J ∩ H = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun v hv =>
    (mem_sdiff.mp (hJ (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2

theorem step_high_bound {J K : Finset (Fin 67)} (h : OrdinaryEnlargementStep G J K) :
    (K ∩ H).card ≤ (J ∩ H).card + 2 := by
  have chain : EnlargementChain J K 1 := .step h.size h.lost (.refl K)
  have hCount := enlargement_chain_high_count (H := H) chain
  omega

theorem Context.low_raw_cap (c : Context G H) {J : Finset (Fin 67)} (hJ : J ⊆ lows H) :
    (∑ v ∈ J, bareDegree G v) ≤ 5 * J.card := by
  have h := sum_le_sum (s := J) fun v hv => c.lowGrade v (mem_sdiff.mp (hJ hv)).2
  simpa [Nat.mul_comm] using h

theorem Context.raw_rank_cap (c : Context G H) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + G.indepNum * (I ∩ H).card :=
  independent_bare_sum_high_low_cap c.lowGrade (fun v _ => bare_degree_le_independence_number G v)

open Classical in
/-- Effective grade at an independent rank, with the high/low cut explicit. -/
theorem Context.effective_rank_cap (c : Context G H) {s : Nat} (hI : G.IsIndepSet I)
    (hSpokes : ∀ v ∈ I ∩ H, spokes G H v ≤ s) :
    effective G I ≤ 5 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  have h := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hSpokeSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ s * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) hSpokes)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at h
  omega

open Classical in
/-- A maximum eleven-, twelve-, or thirteen-set uses at least four highs. -/
theorem Context.maximum_four_highs (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = G.indepNum) : 4 ≤ (I ∩ H).card := by
  have hLocal := ordinary_local_of_maximum_independent hI hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  have hPart := card_sdiff_add_card_inter I H
  have hWidth : (I ∩ H).card ≤ 6 := (card_le_card inter_subset_right).trans_eq c.six
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h11 | h12 | h13
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    rw [h11] at hCap
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal (by omega)
    rw [h12] at hCap
    omega
  · have hFloor := effective_floor_at_independent_thirteen c.no14 hI (by omega)
    rw [h13] at hCap
    omega

open Classical in
/-- The previous width bound forces low independence two below the maximum. -/
theorem Context.low_independence_two_below (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) :
    J.card + 2 ≤ G.indepNum := by
  by_contra! hLarge
  obtain ⟨K, hKJ, hKSize⟩ := exists_subset_card_eq (show G.indepNum - 1 ≤ J.card by omega)
  have hK : G.IsIndepSet K := hJ.mono (coe_subset.mpr hKJ)
  have hKL : K ⊆ lows H := hKJ.trans hJL
  have hEmpty : K ∩ H = ∅ := low_inter_empty hKL
  have hLocal : OrdinaryLocal G K := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hK hNot
    have hJSize : J.card = G.indepNum := by have := hStep.size; omega
    have hGain := step_high_bound (H := H) hStep
    rw [hEmpty] at hGain
    have hFour := c.maximum_four_highs hLower hUpper hJ hJSize
    simp at hGain
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  have hCap := c.low_raw_cap hKL
  have hCases : G.indepNum = 11 ∨ G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h11 | h12 | h13
  · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hK hLocal (by omega)
    omega

open Classical in
/-- The low independence bound caps every high's low spokes. -/
theorem Context.spokes_two_below (c : Context G H)
    (hLower : 11 ≤ G.indepNum) (hUpper : G.indepNum ≤ 13) (u : Fin 67) :
    spokes G H u + 2 ≤ G.indepNum := by
  let C := (lows H).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  exact c.low_independence_two_below hLower hUpper hC (filter_subset _ _)

open Classical in
/-- At independence thirteen, the first low bound already forces five highs. -/
theorem Context.thirteen_maximum_five_highs (c : Context G H)
    (hAlpha : G.indepNum = 13) (hI : G.IsIndepSet I) (hSize : I.card = 13) :
    5 ≤ (I ∩ H).card := by
  have hFloor := effective_floor_at_independent_thirteen c.no14 hI hSize
  change 95 ≤ effective G I at hFloor
  have hCap := c.effective_rank_cap hI (s := 11) (fun v hv => by
    have h := c.spokes_two_below (by omega) (by omega) v
    omega)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- Under a five-high maximum-width constraint, an eleven- or twelve-set
with at most two highs is ordinary local and misses its floor. -/
theorem Context.no_premax_with_two_highs (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 12 ∨ a = 13)
    (hMaximum : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = a →
      5 ≤ (J ∩ H).card)
    (hI : G.IsIndepSet I) (hSize : I.card + 1 = a) (hWidth : (I ∩ H).card ≤ 2) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJSize : J.card = a := by have := hStep.size; omega
    have hGain := step_high_bound (H := H) hStep
    have hFive := hMaximum J hJ hJSize
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := c.raw_rank_cap (I := I)
  rw [hAlpha] at hCap
  have hPart := card_sdiff_add_card_inter I H
  rcases ha with rfl | rfl
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal (by omega)
    omega

open Classical in
/-- Once maximum twelve- or thirteen-sets use five highs, low independence
is at least three below that maximum. -/
theorem Context.low_independence_three_below (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 12 ∨ a = 13)
    (hMaximum : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = a →
      5 ≤ (J ∩ H).card)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) :
    J.card + 3 ≤ a := by
  by_contra! hLarge
  obtain ⟨K, hKJ, hKSize⟩ := exists_subset_card_eq (show a - 2 ≤ J.card by omega)
  have hK : G.IsIndepSet K := hJ.mono (coe_subset.mpr hKJ)
  have hKL : K ⊆ lows H := hKJ.trans hJL
  have hEmpty : K ∩ H = ∅ := low_inter_empty hKL
  have hLocal : OrdinaryLocal G K := by
    by_contra hNot
    obtain ⟨L, hL, hStep⟩ := exists_ordinary_enlargement_step hK hNot
    have hGain := step_high_bound (H := H) hStep
    rw [hEmpty] at hGain
    simp at hGain
    exact c.no_premax_with_two_highs hAlpha ha hMaximum hL (by have := hStep.size; omega) (by omega)
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  have hCap := c.low_raw_cap hKL
  rcases ha with rfl | rfl
  · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hK hLocal (by omega)
    omega

open Classical in
/-- At independence thirteen, the improved low bound forces all six highs
and saturates the 95 effective-contact floor. -/
theorem Context.thirteen_saturated (c : Context G H)
    (hAlpha : G.indepNum = 13) (hI : G.IsIndepSet I) (hSize : I.card = 13) :
    (I ∩ H).card = 6 ∧ effective G I = 95 ∧
      (∀ v, spokes G H v ≤ 10) := by
  have hMax (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJ13 : J.card = 13) :
      5 ≤ (J ∩ H).card := c.thirteen_maximum_five_highs hAlpha hJ hJ13
  have hSpoke (v : Fin 67) : spokes G H v ≤ 10 := by
    let C := (lows H).filter (Bare G v)
    have hC := bareNeighbors_independent G (lows H) v
    have h := c.low_independence_three_below hAlpha (Or.inr rfl) hMax hC (filter_subset _ _)
    change C.card + 3 ≤ 13 at h
    change C.card ≤ 10
    omega
  have hFloor := effective_floor_at_independent_thirteen c.no14 hI hSize
  change 95 ≤ effective G I at hFloor
  have hCap := c.effective_rank_cap hI (s := 10) (fun v _ => hSpoke v)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hWidth : (I ∩ H).card ≤ 6 := (card_le_card inter_subset_right).trans_eq c.six
  exact ⟨by omega, by omega, hSpoke⟩

open Classical in
/-- At independence twelve, the nine-spoke bound forces the same saturated
six-high profile. -/
theorem Context.twelve_saturated_of_nine_spokes (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpoke : ∀ v, spokes G H v ≤ 9)
    (hI : G.IsIndepSet I) (hSize : I.card = 12) :
    (I ∩ H).card = 6 ∧ effective G I = 84 := by
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hSize
  change 84 ≤ effective G I at hFloor
  have hCap := c.effective_rank_cap hI (s := 9) (fun v _ => hSpoke v)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  have hWidth : (I ∩ H).card ≤ 6 := (card_le_card inter_subset_right).trans_eq c.six
  exact ⟨by omega, by omega⟩

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- At independence eleven, an eight-spoke bound closes the maximum rank. -/
theorem Context.eleven_impossible_of_eight_spokes (c : Context G H)
    (hAlpha : G.indepNum = 11) (hSpoke : ∀ v, spokes G H v ≤ 8) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI11 : I.card = 11 := by have := hMax.card_eq; omega
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change 74 ≤ effective G I at hFloor
  have hCap := c.effective_rank_cap hI (s := 8) (fun v _ => hSpoke v)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

open Classical in
/-- The grade-ten rank needs at least three highs in every maximum set,
and the corresponding low independence is at most eight. -/
theorem Context.ten_maximum_three_highs (c : Context G H)
    (hAlpha : G.indepNum = 10) (hI : G.IsIndepSet I) (hSize : I.card = 10) :
    3 ≤ (I ∩ H).card :=
  ten_independent_high_count_ge_three c.fourFree c.no14 hAlpha c.lowGrade hI hSize

open Classical in
theorem Context.ten_low_independence_eight (c : Context G H)
    (hAlpha : G.indepNum = 10) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) : J.card ≤ 8 :=
  ten_independence_low_set_card_le_eight c.fourFree c.no14 hAlpha c.lowGrade hJ hJL

open Classical in
/-- At rank ten, seven low spokes on every high contradict the 63 floor. -/
theorem Context.ten_impossible_of_seven_spokes (c : Context G H)
    (hAlpha : G.indepNum = 10) (hSpoke : ∀ v, spokes G H v ≤ 7) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hI10 : I.card = 10 := by have := hMax.card_eq; omega
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hCap := c.effective_rank_cap hI (s := 7) (fun v _ => hSpoke v)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- Equality in a saturated six-high rank makes the high set independent
and saturates every high's low-spoke cap. -/
theorem Context.saturated_highs (c : Context G H) {a s : Nat}
    (hI : G.IsIndepSet I) (hSize : I.card = a)
    (hWidth : (I ∩ H).card = 6) (hSpoke : ∀ v, spokes G H v ≤ s)
    (hFloor : 5 * (a - 6) + 6 * s ≤ effective G I) :
    G.IsIndepSet H ∧ ∀ v ∈ H, spokes G H v = s := by
  have hEq : I ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by rw [hWidth, c.six])
  have hAll : H ⊆ I := by
    intro v hv
    have hv' : v ∈ I ∩ H := by rw [hEq]; exact hv
    exact (mem_inter.mp hv').1
  have hHInd := hI.mono (coe_subset.mpr hAll)
  have hOmit : H \ I = ∅ := sdiff_eq_empty_iff_subset.mpr hAll
  have hLowCard : (I \ H).card = a - 6 := by
    have h := card_sdiff_add_card_inter I H
    rw [hSize, hWidth] at h
    omega
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + _ ≤ 5 * (I \ H).card +
    (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hMarked
  rw [hOmit, card_empty, hEq, hLowCard] at hMarked
  simp only [sum_empty, add_zero, mul_zero] at hMarked
  have hUpper : (∑ v ∈ H, spokes G H v) ≤ 6 * s := by
    have h := sum_le_sum (s := H) (fun v hv => hSpoke v)
    simpa [c.six, Nat.mul_comm] using h
  have hSum : (∑ v ∈ H, spokes G H v) = ∑ _v ∈ H, s := by
    simp only [sum_const, smul_eq_mul, c.six]
    omega
  have hEach := (sum_eq_sum_iff_of_le (fun v hv => hSpoke v)).mp hSum
  exact ⟨hHInd, fun v hv => hEach v hv⟩

open Classical in
/-- If the low graph has independence at most the exact spoke count, an
independent high set consists of vertices with only bare ordinary edges. -/
theorem Context.saturated_high_is_pure (c : Context G H) {s : Nat}
    (hHInd : G.IsIndepSet H)
    (hLowMax : ∀ J ⊆ lows H, G.IsIndepSet J → J.card ≤ s)
    (hSpoke : ∀ v ∈ H, spokes G H v = s) :
    ∀ v ∈ H, ∀ x, G.Adj v x → Bare G v x := by
  intro v hv x hvx
  refine ⟨hvx, ?_⟩
  rintro ⟨z, hvz, hzx⟩
  have hzLow : z ∈ lows H := by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hzH
    exact hHInd hv hzH hvz.symm.ne hvz.symm
  let C := (lows H).filter (Bare G v)
  have hCInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) v
  have hzMiss (w : Fin 67) (hw : w ∈ C) : ¬ G.Adj z w := by
    intro hzw
    have hvw : Bare G v w := (mem_filter.mp hw).2
    exact hvw.2 ⟨z, hvz, hzw⟩
  have hzOut : z ∉ C := by
    intro hzC
    have hvzBare : Bare G v z := (mem_filter.mp hzC).2
    exact hvzBare.2 ⟨x, hvx.symm, hzx.symm⟩
  have hZInd : G.IsIndepSet (insert z C : Finset (Fin 67)) := indep_insert_of_misses hCInd hzMiss
  have hZSub : insert z C ⊆ lows H := insert_subset hzLow (filter_subset _ _)
  have hBound := hLowMax (insert z C) hZSub hZInd
  have hCSize : C.card = s := hSpoke v hv
  rw [card_insert_of_notMem hzOut, hCSize] at hBound
  omega

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- The final two-swap ledger at ranks eleven and twelve: four selected
highs of grade at most a−1 cannot coexist with a retained low-spoke witness. -/
theorem Context.two_swap_retained_spokes_impossible (c : Context G H) {a : Nat} {u : Fin 67}
    (ha : a = 11 ∨ a = 12) (hAlpha : G.indepNum = a)
    (hI : G.IsIndepSet I) (hSize : I.card = a) (hWidth : (I ∩ H).card = 4)
    (hu : u ∉ I) (hContact : a - 4 ≤ bareContacts G I u)
    (hGrade : ∀ v ∈ I ∩ H, bareDegree G v ≤ a - 1) : False := by
  have hLocal := ordinary_local_of_maximum_independent hI (by omega)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := a - 1) hGrade
  have hPart := card_sdiff_add_card_inter I H
  have huOut : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, hu⟩
  have hExcess := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) huOut
  rcases ha with rfl | rfl
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal (by omega)
    omega

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The saturated high/low contact condition makes a high's low bare
neighborhood local once the next rank requires two highs. -/
theorem Context.saturated_low_neighborhood_local (c : Context G H)
    {C : Finset (Fin 67)} {u : Fin 67}
    (hu : u ∈ H) (hC : G.IsIndepSet C) (hCLow : C ⊆ lows H)
    (hCSize : 2 ≤ C.card) (hOld : ∀ l ∈ C, Bare G u l)
    (hLowCap : ∀ l ∈ lows H, (H.filter (G.Adj l)).card ≤ 2)
    (hNoNext : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = C.card + 1 →
      2 ≤ (J ∩ H).card) : OrdinaryLocal G C := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNot
  have hEmpty : C ∩ H = ∅ := low_inter_empty hCLow
  have hAtLeast := hNoNext J hJ hStep.size
  have hAtMost := step_high_bound (H := H) hStep
  rw [hEmpty] at hAtMost
  have hWidth : (J ∩ H).card = 2 := by simp at hAtMost; omega
  have hChain : OrdinaryEnlargementChain G C J 1 := .step hStep (.refl J)
  have hGain : (J ∩ H).card = (C ∩ H).card + 2 * 1 := by simp [hWidth, hEmpty]
  obtain ⟨_, hLost, _⟩ := enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain
  obtain ⟨l, hl⟩ := card_eq_one.mp hLost
  have hlLost : l ∈ C \ J := by rw [hl]; simp
  have hlC := (mem_sdiff.mp hlLost).1
  have hRetained : 0 < (C ∩ J).card := by
    have h := card_sdiff_add_card_inter C J
    omega
  obtain ⟨w, hw⟩ := card_pos.mp hRetained
  have hwC := (mem_inter.mp hw).1
  have hwJ := (mem_inter.mp hw).2
  have huJ : u ∉ J := by
    intro huJ
    have huw := hOld w hwC
    exact hJ huJ hwJ huw.1.ne huw.1
  have hNew : J ∩ H ⊆ J \ C := by
    intro z hz
    obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
    refine mem_sdiff.mpr ⟨hzJ, ?_⟩
    intro hzC
    exact (mem_sdiff.mp (hCLow hzC)).2 hzH
  have hAll : insert u (J ∩ H) ⊆ H.filter (G.Adj l) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_filter.mpr ⟨hu, (hOld l hlC).1.symm⟩
    · exact mem_filter.mpr ⟨(mem_inter.mp hz).2,
        (hStep.replacement_adj l hlLost z (hNew hz)).symm⟩
  have huNew : u ∉ J ∩ H := fun h => huJ (mem_inter.mp h).1
  have hThree : 3 ≤ (H.filter (G.Adj l)).card := by
    have h := card_le_card hAll
    rw [card_insert_of_notMem huNew, hWidth] at h
    omega
  have hCap := hLowCap l (hCLow hlC)
  omega

open Classical in
/-- Once the next rank forces two highs, a saturated high's bare low
neighborhood is impossible at either rank twelve or rank thirteen. -/
theorem Context.saturated_low_neighborhood_impossible (c : Context G H)
    {a : Nat} {u : Fin 67} (ha : a = 12 ∨ a = 13) (hu : u ∈ H)
    (hSpoke : spokes G H u = a - 3)
    (hLowCap : ∀ l ∈ lows H, (H.filter (G.Adj l)).card ≤ 2)
    (hNoNext : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = a - 2 →
      2 ≤ (J ∩ H).card) : False := by
  let C := (lows H).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCSize : C.card = a - 3 := hSpoke
  have hLocal := c.saturated_low_neighborhood_local hu hC hCLow (by omega)
    (fun l hl => (mem_filter.mp hl).2) hLowCap
    (fun J hJ hJSize => hNoNext J hJ (by omega))
  have hRaw := bareDegree_sum_eq_effective_add_excess hC
  have hCap := c.low_raw_cap hCLow
  rcases ha with rfl | rfl
  · have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal (by omega)
    omega

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- A pure independent high set has bare grade equal to its low spokes. -/
theorem Context.high_grade_of_independent (c : Context G H)
    (hHInd : G.IsIndepSet H) {v : Fin 67} (hv : v ∈ H) :
    bareDegree G v = spokes G H v := by
  let B := univ.filter (Bare G v)
  have hBSub : B ⊆ lows H := by
    intro x hx
    obtain ⟨_, hvx⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hxH
    exact hHInd hv hxH hvx.1.ne hvx.1
  have hEq : B = (lows H).filter (Bare G v) := by
    ext x
    constructor
    · intro hx
      exact mem_filter.mpr ⟨hBSub hx, (mem_filter.mp hx).2⟩
    · intro hx
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  change B.card = ((lows H).filter (Bare G v)).card
  rw [hEq]

open Classical in
/-- A saturated maximum row of pure highs has at most two high neighbors
at every low vertex. -/
theorem Context.saturated_low_high_contacts (c : Context G H) {a s : Nat}
    (hI : G.IsIndepSet I) (hSize : I.card = a)
    (hWidth : (I ∩ H).card = 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ s)
    (hPure : ∀ v ∈ H, ∀ x, G.Adj v x → Bare G v x)
    (hFloor : 5 * (a - 6) + 6 * s ≤ effective G I) :
    ∀ l ∈ lows H, (H.filter (G.Adj l)).card ≤ 2 := by
  have hEq : I ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by rw [hWidth, c.six])
  have hAll : H ⊆ I := by
    intro v hv
    have hv' : v ∈ I ∩ H := by rw [hEq]; exact hv
    exact (mem_inter.mp hv').1
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := s)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hLowCard : (I \ H).card = a - 6 := by omega
  rw [hLowCard, hWidth, Nat.mul_comm s 6] at hCap
  have hExcess : (∑ y ∈ univ \ I, (bareContacts G I y - 2)) = 0 := by omega
  intro l hlL
  by_cases hlI : l ∈ I
  · have hEmpty : H.filter (G.Adj l) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hvH := (mem_filter.mp hv).1
      have hlv := (mem_filter.mp hv).2
      exact hI hlI (hAll hvH) hlv.ne hlv
    simp [hEmpty]
  · have hlOut : l ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, hlI⟩
    have hPoint := single_le_sum (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) hlOut
    rw [hExcess] at hPoint
    have hSub : H.filter (G.Adj l) ⊆ I.filter (Bare G l) := by
      intro v hv
      obtain ⟨hvH, hlv⟩ := mem_filter.mp hv
      have hvl := hPure v hvH l hlv.symm
      have hlvBare : Bare G l v :=
        ⟨hvl.1.symm, fun ⟨z, hlz, hzv⟩ => hvl.2 ⟨z, hzv, hlz⟩⟩
      exact mem_filter.mpr ⟨hAll hvH, hlvBare⟩
    have hBound := card_le_card hSub
    change (H.filter (G.Adj l)).card ≤ bareContacts G I l at hBound
    omega

open Classical in
/-- Once every maximum rank a set selects at least five highs, an
(a−1)-set with at most three highs is local and violates the floor, provided
the selected highs have the saturated grade bound a−3. -/
theorem Context.no_premax_with_three_highs (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 12 ∨ a = 13)
    (hMaximum : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = a →
      6 ≤ (J ∩ H).card)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ a - 3)
    (hI : G.IsIndepSet I) (hSize : I.card + 1 = a) (hWidth : (I ∩ H).card ≤ 3) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJSize : J.card = a := by have := hStep.size; omega
    have hGain := step_high_bound (H := H) hStep
    have hSix := hMaximum J hJ hJSize
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := a - 3)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  rcases ha with rfl | rfl
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal (by omega)
    omega

open Classical in
/-- Under the saturated maximum profile, every independent (a−2)-set has
at least two highs. -/
theorem Context.rank_two_below_has_two_highs (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 12 ∨ a = 13)
    (hMaximum : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = a →
      6 ≤ (J ∩ H).card)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ a - 3)
    (hI : G.IsIndepSet I) (hSize : I.card + 2 = a) : 2 ≤ (I ∩ H).card := by
  by_contra! hWidth
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hGain := step_high_bound (H := H) hStep
    exact c.no_premax_with_three_highs hAlpha ha hMaximum hGrade hJ (by have := hStep.size; omega) (by omega)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := a - 3)
    (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  rcases ha with rfl | rfl
  · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal (by omega)
    omega
  · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    omega

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The saturated six-high profiles at ranks twelve and thirteen are
impossible, given their verified maximum-width and low-independence bounds. -/
theorem Context.saturated_rank_impossible (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 12 ∨ a = 13)
    (hMaximum : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = a →
      6 ≤ (J ∩ H).card)
    (hLowMax : ∀ J ⊆ lows H, G.IsIndepSet J → J.card ≤ a - 3)
    (hSpoke : ∀ v, spokes G H v ≤ a - 3) : False := by
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hMax.isIndepSet
  have hISize : I.card = a := by have := hMax.card_eq; omega
  have hWidthLower := hMaximum I hI hISize
  have hWidthUpper : (I ∩ H).card ≤ 6 := (card_le_card inter_subset_right).trans_eq c.six
  have hWidth : (I ∩ H).card = 6 := by omega
  have hFloor : 5 * (a - 6) + 6 * (a - 3) ≤ effective G I := by
    rcases ha with rfl | rfl
    · have hLocal := ordinary_local_of_maximum_independent hI (by omega)
      have h := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal (by omega)
      change 84 ≤ effective G I at h
      omega
    · have h := effective_floor_at_independent_thirteen c.no14 hI (by omega)
      change 95 ≤ effective G I at h
      omega
  obtain ⟨hHInd, hSpokeExact⟩ := c.saturated_highs hI hISize hWidth hSpoke hFloor
  have hPure := c.saturated_high_is_pure hHInd hLowMax hSpokeExact
  have hGrade (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ a - 3 := by
    rw [c.high_grade_of_independent hHInd hv, hSpokeExact v hv]
  have hLowCap := c.saturated_low_high_contacts hI hISize hWidth hGrade hPure hFloor
  have hNoNext (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJSize : J.card = a - 2) :
      2 ≤ (J ∩ H).card :=
    c.rank_two_below_has_two_highs hAlpha ha hMaximum hGrade hJ (by omega)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < H.card by rw [c.six]; decide)
  exact c.saturated_low_neighborhood_impossible ha hu (hSpokeExact u hu) hLowCap hNoNext

open Classical in
/-- Independence thirteen is impossible for a six-high counterexample. -/
theorem Context.thirteen_impossible (c : Context G H) (hAlpha : G.indepNum = 13) : False := by
  have hMax (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJ13 : J.card = 13) :
      6 ≤ (J ∩ H).card := (c.thirteen_saturated hAlpha hJ hJ13).1.symm.le
  have hFive (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJ13 : J.card = 13) :
      5 ≤ (J ∩ H).card := c.thirteen_maximum_five_highs hAlpha hJ hJ13
  have hLowMax (J : Finset (Fin 67)) (hJL : J ⊆ lows H) (hJ : G.IsIndepSet J) : J.card ≤ 10 := by
    have h := c.low_independence_three_below hAlpha (Or.inr rfl) hFive hJ hJL
    omega
  have hSpoke (v : Fin 67) : spokes G H v ≤ 10 := by
    have h := hLowMax ((lows H).filter (Bare G v)) (filter_subset _ _)
      (bareNeighbors_independent G (lows H) v)
    exact h
  exact c.saturated_rank_impossible hAlpha (Or.inr rfl) hMax hLowMax hSpoke

open Classical in
/-- Independence twelve is impossible once the nine-spoke bound is known. -/
theorem Context.twelve_impossible_of_nine_spokes (c : Context G H)
    (hAlpha : G.indepNum = 12) (hSpoke : ∀ v, spokes G H v ≤ 9) : False := by
  have hMax (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) :
      6 ≤ (J ∩ H).card := (c.twelve_saturated_of_nine_spokes hAlpha hSpoke hJ hJ12).1.symm.le
  have hFive (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) :
      5 ≤ (J ∩ H).card := by have h := hMax J hJ hJ12; omega
  have hLowMax (J : Finset (Fin 67)) (hJL : J ⊆ lows H) (hJ : G.IsIndepSet J) : J.card ≤ 9 := by
    have h := c.low_independence_three_below hAlpha (Or.inl rfl) hFive hJ hJL
    omega
  exact c.saturated_rank_impossible hAlpha (Or.inl rfl) hMax hLowMax hSpoke

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- In the full two-swap gain from bare low neighbors, every chosen high
misses the center and the retained low neighbors charge its raw excess. -/
theorem Context.two_swap_from_bare_lows_impossible (c : Context G H) {a : Nat}
    {C K : Finset (Fin 67)} {u : Fin 67}
    (hAlpha : G.indepNum = a) (ha : a = 11 ∨ a = 12)
    (huH : u ∈ H) (hCSize : C.card + 2 = a) (hCLow : C ⊆ lows H)
    (hOld : ∀ l ∈ C, Bare G u l)
    (hChain : OrdinaryEnlargementChain G C K 2)
    (hK : G.IsIndepSet K) (hKSize : K.card = a) (hWidth : (K ∩ H).card = 4) : False := by
  have hEmpty : C ∩ H = ∅ := low_inter_empty hCLow
  have hGain : (K ∩ H).card = (C ∩ H).card + 2 * 2 := by simp [hWidth, hEmpty]
  obtain ⟨_, hLost, _⟩ := enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain
  have hRetained : (C ∩ K).card + 2 = C.card := by
    have h := card_sdiff_add_card_inter C K
    omega
  have hRetainedPos : 0 < (C ∩ K).card := by rcases ha with rfl | rfl <;> omega
  obtain ⟨w, hw⟩ := card_pos.mp hRetainedPos
  have huK : u ∉ K := by
    intro huK
    have huw := hOld w (mem_inter.mp hw).1
    exact hK huK (mem_inter.mp hw).2 huw.1.ne huw.1
  obtain ⟨pair, hPair, hUnique⟩ := ordinary_saturated_terminal_pairing hChain hGain
  have hMiss (z : Fin 67) (hz : z ∈ K ∩ H) : ¬ G.Adj u z := by
    have hzNew : z ∈ K \ C := by
      refine mem_sdiff.mpr ⟨(mem_inter.mp hz).1, ?_⟩
      intro hzC
      exact (mem_sdiff.mp (hCLow hzC)).2 (mem_inter.mp hz).2
    obtain ⟨l, hl, _⟩ := hUnique z hzNew
    have hzl := (hPair l hl.1).2.2 z hl.2
    have hul := hOld l (mem_sdiff.mp hl.1).1
    exact fun huz => hul.2 ⟨z, huz.symm, hzl⟩
  have huOmit : u ∈ H \ K := mem_sdiff.mpr ⟨huH, huK⟩
  have hOmit : (H \ K).card = 2 := by
    have h := c.high_partition K
    omega
  have hSpoke (z : Fin 67) : spokes G H z + 2 ≤ a := by
    have h := c.spokes_two_below (by rcases ha with rfl | rfl <;> omega)
      (by rcases ha with rfl | rfl <;> omega) z
    omega
  have hGrade (z : Fin 67) (hz : z ∈ K ∩ H) : bareDegree G z ≤ a - 1 := by
    let B := univ.filter (Bare G z)
    have hLow : B \ H = (lows H).filter (Bare G z) := by
      ext x
      simp [B, lows, and_comm]
    have hHigh : B ∩ H ⊆ (H \ K).erase u := by
      intro x hx
      obtain ⟨hxB, hxH⟩ := mem_inter.mp hx
      have hzx := (mem_filter.mp hxB).2
      refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨hxH, ?_⟩⟩
      · intro hxu
        subst x
        exact hMiss z hz hzx.1.symm
      · intro hxK
        exact hK (mem_inter.mp hz).1 hxK hzx.1.ne hzx.1
    have hPart := card_sdiff_add_card_inter B H
    have hHighCard := card_le_card hHigh
    rw [card_erase_of_mem huOmit, hOmit] at hHighCard
    rw [hLow] at hPart
    change spokes G H z + (B ∩ H).card = B.card at hPart
    have hs := hSpoke z
    change B.card ≤ a - 1
    omega
  have hContact : a - 4 ≤ bareContacts G K u := by
    have hSub : C ∩ K ⊆ K.filter (Bare G u) := by
      intro l hl
      exact mem_filter.mpr ⟨(mem_inter.mp hl).2, hOld l (mem_inter.mp hl).1⟩
    have h := card_le_card hSub
    change (C ∩ K).card ≤ bareContacts G K u at h
    rcases ha with rfl | rfl <;> omega
  exact c.two_swap_retained_spokes_impossible ha hAlpha hK hKSize hWidth huK hContact hGrade

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The two forced enlargements exclude a−2 low spokes at independence
eleven and twelve. -/
theorem Context.spokes_three_below_at_eleven_twelve (c : Context G H) {a : Nat}
    (hAlpha : G.indepNum = a) (ha : a = 11 ∨ a = 12)
    {u : Fin 67} (huH : u ∈ H) : spokes G H u + 3 ≤ a := by
  by_contra! hLarge
  let N := (lows H).filter (Bare G u)
  have hN : a - 2 ≤ N.card := by change a - 2 ≤ spokes G H u; omega
  obtain ⟨C, hCN, hCSize⟩ := exists_subset_card_eq hN
  have hC : G.IsIndepSet C := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hCN)
  have hCLow : C ⊆ lows H := hCN.trans (filter_subset _ _)
  have hOld (l : Fin 67) (hl : l ∈ C) : Bare G u l := (mem_filter.mp (hCN hl)).2
  have hCEmpty : C ∩ H = ∅ := low_inter_empty hCLow
  have hCNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    have hCap := c.low_raw_cap hCLow
    rcases ha with rfl | rfl
    · have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal (by omega)
      omega
    · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal (by omega)
      omega
  obtain ⟨J, hJ, hStep1⟩ := exists_ordinary_enlargement_step hC hCNot
  have hJWidth : (J ∩ H).card ≤ 2 := by
    have h := step_high_bound (H := H) hStep1
    rw [hCEmpty] at h
    simp at h
    omega
  have hJNot : ¬ OrdinaryLocal G J := by
    intro hLocal
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    have hCap := c.raw_rank_cap (I := J)
    rw [hAlpha] at hCap
    have hPart := card_sdiff_add_card_inter J H
    have hJSize := hStep1.size
    rcases ha with rfl | rfl
    · have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal (by omega)
      omega
    · have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal (by omega)
      omega
  obtain ⟨K, hK, hStep2⟩ := exists_ordinary_enlargement_step hJ hJNot
  have hKSize : K.card = a := by have h1 := hStep1.size; have h2 := hStep2.size; omega
  have hKFour := c.maximum_four_highs (by rw [hAlpha]; rcases ha with rfl | rfl <;> omega)
    (by rw [hAlpha]; rcases ha with rfl | rfl <;> omega) hK (by omega)
  have hKUpper : (K ∩ H).card ≤ 4 := by
    have h := step_high_bound (H := H) hStep2
    omega
  have hKWidth : (K ∩ H).card = 4 := by omega
  have hChain : OrdinaryEnlargementChain G C K 2 := .step hStep1 (.step hStep2 (.refl K))
  exact c.two_swap_from_bare_lows_impossible hAlpha ha huH (by omega) hCLow hOld
    hChain hK hKSize hKWidth

open Classical in
/-- Independence eleven is impossible in the six-high case. -/
theorem Context.eleven_impossible (c : Context G H) (hAlpha : G.indepNum = 11) : False := by
  have hSpoke (v : Fin 67) : spokes G H v ≤ 8 := by
    by_cases hv : v ∈ H
    · have h := c.spokes_three_below_at_eleven_twelve hAlpha (Or.inl rfl) hv
      omega
    · have h := c.lowGrade v hv
      have hSub : ((lows H).filter (Bare G v)).card ≤ bareDegree G v := by
        exact card_le_card (filter_subset_filter _ (subset_univ _))
      change spokes G H v ≤ bareDegree G v at hSub
      omega
  exact c.eleven_impossible_of_eight_spokes hAlpha hSpoke

open Classical in
/-- Independence twelve is impossible in the six-high case. -/
theorem Context.twelve_impossible (c : Context G H) (hAlpha : G.indepNum = 12) : False := by
  have hSpoke (v : Fin 67) : spokes G H v ≤ 9 := by
    by_cases hv : v ∈ H
    · have h := c.spokes_three_below_at_eleven_twelve hAlpha (Or.inr rfl) hv
      omega
    · have h := c.lowGrade v hv
      have hSub : ((lows H).filter (Bare G v)).card ≤ bareDegree G v := by
        exact card_le_card (filter_subset_filter _ (subset_univ _))
      change spokes G H v ≤ bareDegree G v at hSub
      omega
  exact c.twelve_impossible_of_nine_spokes hAlpha hSpoke

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At rank ten, every low eight that loses at most one member of an
eight-spoke center's bare neighborhood must meet every high. -/
theorem Context.ten_low_eight_dominates_highs (c : Context G H)
    (hAlpha : G.indepNum = 10) {C J : Finset (Fin 67)} {u : Fin 67}
    (huH : u ∈ H) (hC8 : C.card = 8) (hCLow : C ⊆ lows H)
    (hOld : ∀ l ∈ C, Bare G u l) (hJ : G.IsIndepSet J)
    (hJ8 : J.card = 8) (hJLow : J ⊆ lows H) (hNear : (C \ J).card ≤ 1) :
    ∀ v ∈ H, ∃ l ∈ J, G.Adj v l := by
  intro v hv
  by_contra! hMiss
  have hvJ : v ∉ J := fun hvJ => (mem_sdiff.mp (hJLow hvJ)).2 hv
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
  have hI9 : I.card = 9 := by simp [I, hvJ, hJ8]
  have hOne : (I ∩ H).card = 1 := by
    have hEq : I ∩ H = {v} := by
      ext x
      simp only [I, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | hxJ, hxH⟩
        · rfl
        · exact ((mem_sdiff.mp (hJLow hxJ)).2 hxH).elim
      · intro h
        subst x
        exact ⟨Or.inl rfl, hv⟩
    rw [hEq, card_singleton]
  have hINot : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCap := c.raw_rank_cap (I := I)
    rw [hAlpha] at hCap
    have hPart := card_sdiff_add_card_inter I H
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hINot
  have hK10 : K.card = 10 := by have := hStep.size; omega
  have hAtLeast := c.ten_maximum_three_highs hAlpha hK hK10
  have hGain := step_high_bound (H := H) hStep
  have hKWidth : (K ∩ H).card = 3 := by omega
  have hMissed : C \ K ⊆ (C \ J) ∪ (I \ K) := by
    intro x hx
    obtain ⟨hxC, hxK⟩ := mem_sdiff.mp hx
    by_cases hxJ : x ∈ J
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_insert_of_mem hxJ, hxK⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hxC, hxJ⟩)
  have hLost : (C \ K).card ≤ 2 := by
    have h := (card_le_card hMissed).trans (card_union_le _ _)
    have hStepLost := hStep.lost
    omega
  have hRetained : 6 ≤ (C ∩ K).card := by
    have h := card_sdiff_add_card_inter C K
    omega
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (C ∩ K).card by omega)
  have huK : u ∉ K := by
    intro huK
    have huw := hOld w (mem_inter.mp hw).1
    exact hK huK (mem_inter.mp hw).2 huw.1.ne huw.1
  have hContact : 6 ≤ bareContacts G K u := by
    have hSub : C ∩ K ⊆ K.filter (Bare G u) := by
      intro l hl
      exact mem_filter.mpr ⟨(mem_inter.mp hl).2, hOld l (mem_inter.mp hl).1⟩
    have h := card_le_card hSub
    change (C ∩ K).card ≤ bareContacts G K u at h
    omega
  have hLocal := ordinary_local_of_maximum_independent hK (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK hLocal hK10
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  have hCap := c.raw_rank_cap (I := K)
  rw [hAlpha] at hCap
  have hPart := card_sdiff_add_card_inter K H
  have huOut : u ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, huK⟩
  have hExcess := single_le_sum (f := fun x => bareContacts G K x - 2)
    (fun _ _ => Nat.zero_le _) huOut
  omega

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph AtMostFiveHigh

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The six-high rank-ten low-eight incidence ledger. -/
theorem Context.ten_low_eight_fibers (c : Context G H) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ8 : J.card = 8)
    (hMax : ∀ K ⊆ lows H, G.IsIndepSet K → K.card ≤ 8) :
    (∀ a ∈ J, G.IsClique (fiber G J (lows H \ J) a : Set (Fin 67))) ∧
    2 + (∑ v ∈ H, ordinaryContacts G J v) ≤ (oneContact G J (lows H \ J)).card := by
  have hNo : ¬ enlargesIn G J (lows H) := by
    rintro ⟨K, hKL, hK, hCard, _⟩
    have h := hMax K hKL hK
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJL hNo
  have hInc := induced_incidence_bound hJ hJL hDom
  have hL : (lows H).card = 61 := c.low_size
  rw [hL, hJ8] at hInc
  have hTotal : (∑ a ∈ J, G.degree a) ≤ 104 := by
    simpa [hJ8] using (sum_le_sum (s := J) (fun v _ => c.degree v))
  have hSplit : (∑ a ∈ J, ordinaryContacts G (lows H) a) +
      (∑ a ∈ J, ordinaryContacts G H a) = ∑ a ∈ J, G.degree a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)
  have hSwap : (∑ a ∈ J, ordinaryContacts G H a) = ∑ v ∈ H, ordinaryContacts G J v := by
    have hAt (v : Fin 67) (hv : v ∈ H) :
        ordinaryContacts G J v = (J.bipartiteAbove G.Adj v).card := by rfl
    rw [sum_congr rfl hAt, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    apply sum_congr rfl
    intro a ha
    change (H.filter (G.Adj a)).card = (H.bipartiteBelow G.Adj a).card
    congr 1
    ext v
    simp [mem_bipartiteBelow, G.adj_comm a v]
  rw [hSwap] at hSplit
  exact ⟨hFib, by omega⟩

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph AtMostFiveHigh

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A singleton high contact cannot sit at a low anchor with two ordinary
private low holders. -/
theorem Context.ten_singleton_anchor_private_le_one (c : Context G H)
    (hAlpha : G.indepNum = 10) {C : Finset (Fin 67)} {u v a : Fin 67}
    (huH : u ∈ H) (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H)
    (hOld : ∀ l ∈ C, Bare G u l) (ha : a ∈ C) (hv : v ∈ fiber G C H a)
    (hFib : G.IsClique (fiber G C (lows H \ C) a : Set (Fin 67))) :
    (fiber G C (lows H \ C) a).card ≤ 1 := by
  by_contra! hLarge
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < (fiber G C (lows H \ C) a).card by omega)
  have hMeet (K : Finset (Fin 67)) (hKL : K ⊆ lows H) (hK : G.IsIndepSet K)
      (hK8 : K.card = 8) (hKeep : 7 ≤ (C ∩ K).card) : 0 < ordinaryContacts G K v := by
    have hNear : (C \ K).card ≤ 1 := by
      have h := card_sdiff_add_card_inter C K
      omega
    obtain ⟨l, hl, hvl⟩ := c.ten_low_eight_dominates_highs hAlpha huH hC8 hCL hOld hK hK8 hKL hNear
      v (mem_filter.mp hv).1
    exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hvl⟩⟩
  exact four_clique_absurd c.fourFree (fiber_contact hx).2.symm (fiber_contact hy).2.symm
    (hFib hx hy hxy) (fiber_contact hv).2
    (low_holder_seen hC hCL hC8 ha hv hx hMeet)
    (low_holder_seen hC hCL hC8 ha hv hy hMeet)

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph AtMostFiveHigh

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Two nonadjacent singleton peers at one low anchor contradict the
rank-ten effective floor. -/
theorem Context.ten_two_singleton_peers_impossible (c : Context G H)
    (hAlpha : G.indepNum = 10) {C : Finset (Fin 67)} {u v w a : Fin 67}
    (huH : u ∈ H) (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hCL : C ⊆ lows H)
    (hOld : ∀ l ∈ C, Bare G u l) (ha : a ∈ C)
    (hv : v ∈ fiber G C H a) (hw : w ∈ fiber G C H a)
    (hvw : v ≠ w) (hMiss : ¬ G.Adj v w) : False := by
  have hvH := (mem_filter.mp hv).1
  have hwH := (mem_filter.mp hw).1
  have hvOut : v ∉ C := fun hvC => (mem_sdiff.mp (hCL hvC)).2 hvH
  have hwOut : w ∉ C := fun hwC => (mem_sdiff.mp (hCL hwC)).2 hwH
  let I := insert v (insert w (C.erase a))
  obtain ⟨hI, hISize⟩ := swap_two hC ha (fiber_private hv hvOut) (fiber_private hw hwOut) hvw hMiss
  change G.IsIndepSet I at hI
  change I.card = C.card + 1 at hISize
  have hI9 : I.card = 9 := by omega
  have hIWidth : (I ∩ H).card ≤ 2 := by
    have hSub : I ∩ H ⊆ {v, w} := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxI
      · simp
      · rcases mem_insert.mp hxI with rfl | hxC
        · simp
        · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hxC))).2 hxH).elim
    have h := card_le_card hSub
    have hPairCard : ({v, w} : Finset (Fin 67)).card ≤ 2 := by
      have hPair := card_insert_le v ({w} : Finset (Fin 67))
      simpa using hPair
    omega
  have hKept : 7 ≤ (C ∩ I).card := by
    have hSub : C.erase a ⊆ C ∩ I := by
      intro x hx
      exact mem_inter.mpr ⟨mem_of_mem_erase hx, mem_insert_of_mem (mem_insert_of_mem hx)⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem ha, hC8] at h
    omega
  have hIContact : 7 ≤ bareContacts G I u := by
    have hSub : C ∩ I ⊆ I.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2, hOld x (mem_inter.mp hx).1⟩
    exact hKept.trans (card_le_card hSub)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C ∩ I).card by omega)
  have huI : u ∉ I := by
    intro huI
    have hux := hOld x (mem_inter.mp hx).1
    exact hI huI (mem_inter.mp hx).2 hux.1.ne hux.1
  have hINot : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCap := c.raw_rank_cap (I := I)
    rw [hAlpha] at hCap
    have hPart := card_sdiff_add_card_inter I H
    have hExcess := single_le_sum (f := fun z => bareContacts G I z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hINot
  have hK10 : K.card = 10 := by have := hStep.size; omega
  have hKWidth : (K ∩ H).card ≤ 4 := by
    have h := step_high_bound (H := H) hStep
    omega
  have hLost : ((C ∩ I) \ K).card ≤ 1 := by
    have hSub : (C ∩ I) \ K ⊆ I \ K := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hStep.lost
  have hRetain : 6 ≤ (C ∩ I ∩ K).card := by
    have h := card_sdiff_add_card_inter (C ∩ I) K
    omega
  have hKLowContact : 6 ≤ bareContacts G (K \ H) u := by
    have hSub : C ∩ I ∩ K ⊆ (K \ H).filter (Bare G u) := by
      intro x hx
      have hxC := (mem_inter.mp (mem_inter.mp hx).1).1
      have hxK := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxK, (mem_sdiff.mp (hCL hxC)).2⟩, hOld x hxC⟩
    exact hRetain.trans (card_le_card hSub)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (C ∩ I ∩ K).card by omega)
  have huK : u ∉ K := by
    intro huK
    have huy := hOld y (mem_inter.mp (mem_inter.mp hy).1).1
    exact hK huK (mem_inter.mp hy).2 huy.1.ne huy.1
  have hLocal := ordinary_local_of_maximum_independent hK (by omega)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK hLocal hK10
  change 63 ≤ effective G K at hFloor
  have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hK
    (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  have hSpoke (z : Fin 67) : spokes G H z ≤ 8 := by
    exact c.ten_low_independence_eight hAlpha (bareNeighbors_independent G (lows H) z) (filter_subset _ _)
  have hSpokeSum : (∑ z ∈ K ∩ H, spokes G H z) ≤ 8 * (K ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := K ∩ H) (fun z _ => hSpoke z))
  have huOut : u ∈ H \ K := mem_sdiff.mpr ⟨huH, huK⟩
  have hCharge := single_le_sum (f := fun z => bareContacts G (K \ H) z)
    (fun _ _ => Nat.zero_le _) huOut
  have hPart := card_sdiff_add_card_inter K H
  have hHigh := c.high_partition K
  change effective G K + _ ≤ 5 * (K \ H).card + (∑ z ∈ K ∩ H, spokes G H z) +
    2 * (H \ K).card at hMarked
  omega

end
end Erdos151.Order67.SixHigh

namespace Erdos151.Order67.SixHigh

open Finset SimpleGraph AtMostFiveHigh

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The singleton-fiber ledger rules out an eight-spoke high at independence ten. -/
theorem Context.ten_high_spokes_seven (c : Context G H)
    (hAlpha : G.indepNum = 10) {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 := by
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hMax (J : Finset (Fin 67)) (hJL : J ⊆ lows H) (hJ : G.IsIndepSet J) : J.card ≤ 8 :=
    c.ten_low_independence_eight hAlpha hJ hJL
  have hC8 : C.card = 8 := by
    have h := hMax C hCL hC
    change 7 < C.card at hLarge
    omega
  have hOld (l : Fin 67) (hl : l ∈ C) : Bare G u l := (mem_filter.mp hl).2
  have hAll (v : Fin 67) (hv : v ∈ H) : 0 < ordinaryContacts G C v := by
    obtain ⟨l, hl, hvl⟩ := c.ten_low_eight_dominates_highs hAlpha hu hC8 hCL hOld hC hC8 hCL
      (by simp) v hv
    exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, hvl⟩⟩
  obtain ⟨hFib, hBudget⟩ := c.ten_low_eight_fibers hC hCL hC8 hMax
  have hu8 : ordinaryContacts G C u = 8 := by
    change (C.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hC8]
  have hPeers : (H.erase u).card = 5 := by rw [card_erase_of_mem hu, c.six]
  have hSplit := sum_erase_add H (ordinaryContacts G C) hu
  rw [hu8] at hSplit
  have hCap (a : Fin 67) (ha : a ∈ C) : (fiber G C (lows H \ C) a).card ≤ 2 :=
    fiber_card_le_two c.fourFree (hFib a ha)
  have hSum := sum_le_sum (s := C) (g := fun _ => (2 : Nat)) hCap
  rw [sum_fiber_sizes, sum_const, smul_eq_mul, hC8] at hSum
  have hPeerSum : (∑ v ∈ H.erase u, ordinaryContacts G C v) ≤ 6 := by omega
  let S := (H.erase u).filter fun v => ordinaryContacts G C v = 1
  have hEach (v : Fin 67) (hv : v ∈ H.erase u) :
      2 ≤ ordinaryContacts G C v + (if ordinaryContacts G C v = 1 then 1 else 0) := by
    have hPos := hAll v (mem_of_mem_erase hv)
    split <;> omega
  have hSumPeers := sum_le_sum (s := H.erase u) hEach
  have hSCount : (∑ v ∈ H.erase u, if ordinaryContacts G C v = 1 then 1 else 0) = S.card := by
    rw [← sum_filter]
    simp [S]
  simp only [sum_add_distrib] at hSumPeers
  rw [hSCount] at hSumPeers
  simp only [sum_const, smul_eq_mul, hPeers] at hSumPeers
  have hS4 : 4 ≤ S.card := by omega
  let D := C.filter fun a => (fiber G C (lows H \ C) a).card ≤ 1
  have hDefEach (a : Fin 67) (ha : a ∈ C) :
      (fiber G C (lows H \ C) a).card +
        (if (fiber G C (lows H \ C) a).card ≤ 1 then 1 else 0) ≤ 2 := by
    have h := hCap a ha
    split <;> omega
  have hDef := sum_le_sum (s := C) hDefEach
  have hDCount : (∑ a ∈ C, if (fiber G C (lows H \ C) a).card ≤ 1 then 1 else 0) = D.card := by
    rw [← sum_filter]
    simp [D]
  simp only [sum_add_distrib] at hDef
  rw [sum_fiber_sizes, hDCount] at hDef
  simp only [sum_const, smul_eq_mul, hC8] at hDef
  have hPeerLow : 5 ≤ ∑ v ∈ H.erase u, ordinaryContacts G C v := by
    have h := sum_le_sum (s := H.erase u) (f := fun _ => (1 : Nat))
      (fun v hv => hAll v (mem_of_mem_erase hv))
    simpa [hPeers] using h
  have hDOne : D.card ≤ 1 := by omega
  have hFiberFor (v : Fin 67) (hv : v ∈ S) : ∃ a ∈ D, v ∈ fiber G C H a := by
    have hvPeer := (mem_filter.mp hv).1
    have hvOne : (C.filter (G.Adj v)).card = 1 := (mem_filter.mp hv).2
    obtain ⟨a, ha⟩ := card_eq_one.mp hvOne
    have hvFiber : v ∈ fiber G C H a := mem_filter.mpr ⟨mem_of_mem_erase hvPeer, ha⟩
    have haC := (fiber_contact hvFiber).1
    have hPrivate := c.ten_singleton_anchor_private_le_one hAlpha hu hC hC8 hCL hOld haC hvFiber (hFib a haC)
    exact ⟨a, mem_filter.mpr ⟨haC, hPrivate⟩, hvFiber⟩
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a, haD, hvFiber⟩ := hFiberFor v hv
  have hClique : G.IsClique (S : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hMiss
    obtain ⟨ax, haxD, hxFiber⟩ := hFiberFor x hx
    obtain ⟨ay, hayD, hyFiber⟩ := hFiberFor y hy
    have hAx : ax = a := card_le_one.mp hDOne ax haxD a haD
    have hAy : ay = a := card_le_one.mp hDOne ay hayD a haD
    subst ax
    subst ay
    exact c.ten_two_singleton_peers_impossible hAlpha hu hC hC8 hCL hOld
      (mem_filter.mp haD).1 hxFiber hyFiber hxy hMiss
  obtain ⟨T, hTS, hT4⟩ := exists_subset_card_eq hS4
  exact c.fourFree T ⟨hClique.subset (coe_subset.mpr hTS), hT4⟩

open Classical in
/-- Independence ten is impossible in the six-high case. -/
theorem Context.ten_impossible (c : Context G H) (hAlpha : G.indepNum = 10) : False := by
  have hSpoke (v : Fin 67) : spokes G H v ≤ 7 := by
    by_cases hv : v ∈ H
    · exact c.ten_high_spokes_seven hAlpha hv
    · have h := c.lowGrade v hv
      have hSub : ((lows H).filter (Bare G v)).card ≤ bareDegree G v := by
        exact card_le_card (filter_subset_filter _ (subset_univ _))
      change spokes G H v ≤ bareDegree G v at hSub
      omega
  exact c.ten_impossible_of_seven_spokes hAlpha hSpoke

end
end Erdos151.Order67.SixHigh

#print axioms Erdos151.Order67.SixHigh.Context.ten_impossible
#print axioms Erdos151.Order67.SixHigh.Context.eleven_impossible
#print axioms Erdos151.Order67.SixHigh.Context.twelve_impossible
#print axioms Erdos151.Order67.SixHigh.Context.thirteen_impossible
