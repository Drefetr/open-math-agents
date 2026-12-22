import Order67ThirteenHighElevenIsolatedBudget
import Order67DominatingEightPrivate
import Order67NormalForm

/-! Six or more eight-spoke highs are impossible at independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
/-- The low eight-spoke set would be local by the near-nine exclusion, while
its outside common neighbor and the ordinary private budget forbid locality. -/
theorem rank_eleven_six_eights_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : 6 ≤ (isolates G H).card) : False := by
  classical
  obtain ⟨u, huU⟩ := card_pos.mp (by omega : 0 < (isolates G H).card)
  have huH := (mem_filter.mp huU).1
  have hu8 := (mem_filter.mp huU).2
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := by simpa [C] using bareNeighbors_independent G (lows H) u
  have huC : u ∉ C := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 huH
  have hCL : C ⊆ lows H := filter_subset _ _
  have hEmpty : C ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (mem_sdiff.mp (hCL (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S :=
    fun ⟨S, hSize, hSafe⟩ => by have := c.no14 S hSafe; omega
  have hNotLocal := common_neighbor_eight_not_ordinary_local c.fourFree hC8 hC huC
    (fun x hx => (mem_filter.mp hx).2.1)
    (fun x hx => degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe x)
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hJ9 : J.card = 9 := by rw [hStep.size, hC8]
  have hChain : EnlargementChain C J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  rw [hEmpty, card_empty, zero_add] at hJWidth
  have hKeep := enlargement_chain_retains_lows hChain (empty_subset C) (Subset.rfl : C ⊆ C) (by simp)
  have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
    intro v hv
    have hvC := (mem_inter.mp hv).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,
      (mem_sdiff.mp (hCL hvC)).2⟩, (mem_filter.mp hvC).2⟩
  have hCount := card_le_card hSub
  change (C ∩ J).card ≤ bareContacts G (J \ H) u at hCount
  have hRet : 7 ≤ bareContacts G (J \ H) u := by
    simp only [empty_sdiff, card_empty, Nat.sub_zero] at hKeep
    omega
  exact rank_eleven_six_eights_no_nine_two_highs_seven_retained c hH hAlpha hMany huU hJ hJ9
    (by omega) hRet

open Classical in
/-- Under the rank-eleven counterexample hypotheses at most five highs have eight spokes. -/
theorem rank_eleven_eight_spoke_highs_card_le_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    (isolates G H).card ≤ 5 := by
  by_contra! h
  exact rank_eleven_six_eights_impossible c hH hAlpha (by omega)

#print axioms rank_eleven_eight_spoke_highs_card_le_five
#print axioms rank_eleven_six_eights_impossible
end Erdos151.Order67
