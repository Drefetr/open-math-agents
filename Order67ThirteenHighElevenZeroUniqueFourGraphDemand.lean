import Order67ThirteenHighElevenZeroUniqueFourGraphColumns
import Order67BarePacking

/-! The effective-floor calculation gives the capped S-to-W demand. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (effective)
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_zero_unique_four_graph_column_demand
    {G : SimpleGraph (Fin 67)} {B H S W : Finset (Fin 67)} {p : Fin 67}
    (hBInd : G.IsIndepSet B) (hEff : 74 ≤ effective G B)
    (hRaw : (∑ x ∈ B, bareDegree G x) ≤ 20 + ∑ s ∈ S, bareDegree G s)
    (hpNotB : p ∉ B) (hpContacts : bareContacts G B p = 11)
    (hpW : p ∉ W) (hWNotB : ∀ w ∈ W, w ∉ B) (hSsubB : S ⊆ B)
    (hCut : (∑ s ∈ S, bareDegree G s) =
      56 - (∑ s ∈ S, (7 - spokes G H s)) +
        ∑ w ∈ W, bareContacts G S w)
    (hDelta : (∑ s ∈ S, (7 - spokes G H s)) ≤ 3) :
    7 + (∑ s ∈ S, (7 - spokes G H s)) ≤
      ∑ w ∈ W, min (bareContacts G S w) 2 := by
  let X := (univ : Finset (Fin 67)) \ B
  let Y := insert p W
  let d := fun w => bareContacts G S w
  let e := fun w => bareContacts G B w - 2
  have hpX : p ∈ X := mem_sdiff.mpr ⟨mem_univ _, hpNotB⟩
  have hWsubX : W ⊆ X := by
    intro w hw
    exact mem_sdiff.mpr ⟨mem_univ _, hWNotB w hw⟩
  have hYsubX : Y ⊆ X := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxW
    · exact hpX
    · exact hWsubX hxW
  have hPex : e p = 9 := by simp [e, hpContacts]
  have hMon (w : Fin 67) (hw : w ∈ W) :
      bareContacts G S w ≤ bareContacts G B w := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨hSsubB (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  have hWe : (∑ w ∈ W, e w) ≥ ∑ w ∈ W, (d w - 2) := by
    apply sum_le_sum
    intro w hw
    have hm := hMon w hw
    simp only [e, d]
    omega
  have hYsum : (∑ x ∈ Y, e x) = 9 + ∑ w ∈ W, e w := by
    simp [Y, hpW, hPex, sum_insert]
  have hExLower : 9 + (∑ w ∈ W, (d w - 2)) ≤
      ∑ x ∈ X, (bareContacts G B x - 2) := by
    calc
      _ ≤ ∑ x ∈ Y, e x := by rw [hYsum]; omega
      _ ≤ ∑ x ∈ X, (bareContacts G B x - 2) := by
        apply sum_le_sum_of_subset_of_nonneg hYsubX
        intro x hxX hxNotY
        exact Nat.zero_le _
  have hRawEq := bareDegree_sum_eq_effective_add_excess (G := G) hBInd
  change (∑ x ∈ B, bareDegree G x) = effective G B +
    ∑ x ∈ X, (bareContacts G B x - 2) at hRawEq
  have hLower : 83 + (∑ w ∈ W, (d w - 2)) ≤
      ∑ x ∈ B, bareDegree G x := by
    rw [hRawEq]
    have hEffEx : 83 + (∑ w ∈ W, (d w - 2)) ≤
        effective G B + ∑ x ∈ X, (bareContacts G B x - 2) := by omega
    exact hEffEx
  have hSbound : 63 + (∑ w ∈ W, (d w - 2)) ≤
      ∑ s ∈ S, bareDegree G s := by omega
  have hCut' : 63 + (∑ w ∈ W, (d w - 2)) ≤
      56 - (∑ s ∈ S, (7 - spokes G H s)) + ∑ w ∈ W, d w := by
    rw [← hCut]
    exact hSbound
  have hDecomp : (∑ w ∈ W, d w) =
      (∑ w ∈ W, min (d w) 2) + (∑ w ∈ W, (d w - 2)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro w hw
    simp only [d]
    omega
  rw [hDecomp] at hCut'
  have hCap : 7 + (∑ s ∈ S, (7 - spokes G H s)) ≤
      ∑ w ∈ W, min (d w) 2 := by omega
  simpa [d] using hCap

#print axioms rank_eleven_zero_unique_four_graph_column_demand

open Classical in
theorem rank_eleven_zero_unique_four_graph_column_profile_from_row
    {G : SimpleGraph (Fin 67)} {B H S W : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hSplit : H = insert p S ∪ W) (hpW : p ∉ W) (hDisjSW : Disjoint S W)
    (hSrow : S = H.filter (Bare G p)) (hS7 : S.card = 7)
    (hDelta : (∑ s ∈ S, (7 - spokes G H s)) ≤ 3)
    (hNoD : ∀ s ∈ S, bareDegree G s = 10 → spokes G H s ≠ 6)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hBInd : G.IsIndepSet B) (hEff : 74 ≤ effective G B)
    (hRaw : (∑ x ∈ B, bareDegree G x) ≤ 20 + ∑ s ∈ S, bareDegree G s)
    (hpNotB : p ∉ B) (hpContacts : bareContacts G B p = 11)
    (hWNotB : ∀ w ∈ W, w ∉ B) (hSsubB : S ⊆ B) :
    (∀ w ∈ W, bareContacts G S w ≤ 3) ∧
      (W.filter (fun w => 3 ≤ bareContacts G S w)).card ≤ 1 ∧
      (∑ w ∈ W, bareContacts G S w) ≤
        8 + (∑ s ∈ S, (7 - spokes G H s)) := by
  have hCut := rank_eleven_zero_unique_four_cut_identity
    c hH hZero hSplit hpW hDisjSW hSrow hS7 hDelta
  have hDemand := rank_eleven_zero_unique_four_graph_column_demand
    hBInd hEff hRaw hpNotB hpContacts hpW hWNotB hSsubB hCut hDelta
  exact rank_eleven_zero_unique_four_graph_column_profile c hH hAlpha
    hZero hSplit hpW hDisjSW hSrow hS7 hDelta hNoD hUnique hDemand

#print axioms rank_eleven_zero_unique_four_graph_column_profile_from_row
end Erdos151.Order67
