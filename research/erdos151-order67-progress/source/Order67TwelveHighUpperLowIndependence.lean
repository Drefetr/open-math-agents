import Order67TwelveHighUpperLargeDegrees
import Order67ManyHighUpperGradesLowNine
import Order67LowNineResidualBudget

/-! Low independence at most eight follows from the verified packing and residual bounds. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph TwelveAnchorFloor
open ElevenHighThirteen (lows spokes effective)
open ManyHigh (spokeDeficit missedHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.no_low_independent_ten (c : Context G H)
    {C : Finset (Fin 67)} (hC : G.IsIndepSet C) (hCL : C ⊆ lows H) (hC10 : C.card = 10) : False := by
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hSize := (enlargement_chain_bounds hChain).1
  have hInitial : C ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (mem_sdiff.mp (hCL (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hInitial, card_empty, zero_add] at hWidth
  have hTop := hI.card_le_indepNum.trans c.alpha
  have hPart := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hMax := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade (fun v _ =>
    (bare_degree_le_independence_number G v).trans c.alpha)
  have hRank : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal h
    omega
  · have : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
    omega
  · have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal h
    have hBudget := c.many.unmarked_budget hI
    rw [c.twelve] at hBudget
    have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 + (8 - spokes G H v) := by
      have hCap := c.grade_add_spokes_le_seventeen (mem_inter.mp hv).2
      omega
    have hHigh := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
    change _ ≤ (I ∩ H).card * 9 + spokeDeficit G H I at hHigh
    have hSplit := c.many.raw_partition_bound I
    omega
  · let S := I ∩ H
    let A := S.filter fun v => spokes G H v = 8
    have hMarks := c.thirteen_has_six_eight_spokes hI h
    change 6 ≤ A.card at hMarks
    change S.card + _ ≤ _ at hWidth
    have hA : A = S := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hCap := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade (fun v hv => by
      have hvA : v ∈ A := by rw [hA]; exact hv
      exact c.eight_spoke_grade_le_nine (mem_inter.mp hv).2 (mem_filter.mp hvA).2)
    change _ ≤ 5 * (I \ H).card + 9 * S.card at hCap
    change (I \ H).card + S.card = I.card at hPart
    have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen c.many.no14 hI h
    omega

open Classical in
theorem Context.low_independence_le_eight (c : Context G H)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hIL : I ⊆ lows H) : I.card ≤ 8 := by
  by_contra! hLarge
  obtain ⟨J, hJI, hJ9⟩ := exists_subset_card_eq (show 9 ≤ I.card from hLarge)
  have hJ := hI.mono (coe_subset.mpr hJI)
  have hJL := hJI.trans hIL
  have hLow (v : Fin 67) (hv : v ∈ J) : bareDegree G v ≤ 5 :=
    c.many.lowGrade v (mem_sdiff.mp (hJL hv)).2
  have hMiss := c.many.low_nine_misses_at_most_eight c.alpha hJ hJ9 hJL
  have hMissAll : ((univ \ J).filter fun x => (ordinaryNeighbors (G := G) J x).card = 0) ⊆
      missedHighs G H J := by
    intro x hx
    obtain ⟨hxOut, hxZero⟩ := mem_filter.mp hx
    have hxJ := (mem_sdiff.mp hxOut).2
    have hxNo (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x a := by
      intro hEdge
      have hMem : a ∈ ordinaryNeighbors (G := G) J x := mem_ordinaryNeighbors.mpr ⟨ha, hEdge⟩
      have hPos := card_pos.mpr ⟨a, hMem⟩
      omega
    have hxH : x ∈ H := by
      by_contra hLow
      have hIns : G.IsIndepSet (insert x J : Finset (Fin 67)) := indep_insert_of_misses hJ hxNo
      have h10 : (insert x J).card = 10 := by rw [card_insert_of_notMem hxJ, hJ9]
      exact c.no_low_independent_ten hIns (insert_subset (mem_sdiff.mpr ⟨mem_univ _, hLow⟩) hJL) h10
    exact mem_filter.mpr ⟨hxH, hxNo⟩
  exact low_nine_residue_budget_impossible c.many.fourFree c.many.no14 hJ hJ9 hLow
    ((card_le_card hMissAll).trans hMiss)

#print axioms Context.low_independence_le_eight

end Erdos151.Order67.TwelveHighUpper
