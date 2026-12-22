import Order67ThirteenHighTwelveElevenThreeLocalNoALeafPrivateCliques
import Order67PrivateGroups

/-! At least 22 ordinary private outsiders of the leaf row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_leaf_private_lower
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hqS : q ∈ bareRow G u ∩ H) (hq7 : spokes G H q = 7) :
    22 ≤ ((univ \ bareRow G q).filter fun y => ((bareRow G q).filter (G.Adj y)).card = 1).card := by
  let A := bareRow G q
  have hTypes := rank_twelve_eleven_three_local_row_no_nine_seven_or_ten_old_types c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hNoTen
  have hq8 : bareDegree G q = 8 := by rcases hTypes.1 q hqS with h | h <;> omega
  have hA : G.IsIndepSet A := bare_row_independent q
  have hA8 : A.card = 8 := (bare_row_card q).trans hq8
  have hqA : q ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have huq := (mem_filter.mp (mem_inter.mp hqS).1).2
  have hqu : Bare G q u := ⟨huq.1.symm, fun ⟨a, hqa, hua⟩ => huq.2 ⟨a, hua, hqa⟩⟩
  have huA : u ∈ A := mem_filter.mpr ⟨mem_univ _, hqu⟩
  have hAH : A ∩ H = {u} := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change (A ∩ H).card + spokes G H q = bareDegree G q at hc
    have hOne : (A ∩ H).card = 1 := by omega
    obtain ⟨v, hv⟩ := card_eq_one.mp hOne
    have huMem : u ∈ A ∩ H := mem_inter.mpr ⟨huA, huH⟩
    rw [hv] at huMem
    have huv : u = v := mem_singleton.mp huMem
    simpa [huv] using hv
  have hALow7 : (A \ H).card = 7 := by
    have hc := card_sdiff_add_card_inter A H
    rw [hAH, card_singleton, hA8] at hc
    omega
  have hPure := rank_twelve_grade_eleven_three_spokes_pure c hH hAlpha hSpokes huH hu11 (by omega)
  have hNeighbor : G.neighborFinset u = bareRow G u := by
    ext x
    simp only [mem_neighborFinset, bareRow, mem_filter, mem_univ, true_and]
    exact ⟨fun h => hPure x h, fun h => h.1⟩
  have huDegree : G.degree u = 11 := by
    rw [← G.card_neighborFinset_eq_degree, hNeighbor]
    exact (bare_row_card u).trans hu11
  have hDom := rank_twelve_eleven_three_unique_hub_no_a_leaf_row_dominates c hH hAlpha hSpokes
    huH hu11 hu3 hUnique hNoA hNoTen hqS hq7
  have hOrd := ordinary_private_card_add_degree_sum hA hDom
  change (∑ a ∈ A, G.degree a) + ((univ \ A).filter fun y => (A.filter (G.Adj y)).card = 1).card =
    2 * (67 - A.card) + ∑ y ∈ univ \ A, ((A.filter (G.Adj y)).card - 2) at hOrd
  have hQContacts : (A.filter (G.Adj q)).card = 8 := by
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2.1), hA8]
  have hCharge := single_le_sum (s := univ \ A) (f := fun y => (A.filter (G.Adj y)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqA⟩)
  have hDegreeCap (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using c.no14 (G.neighborFinset x)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.fourFree x)
  have hLow := sum_le_sum (s := A \ H) (fun x _ => hDegreeCap x)
  rw [sum_const, smul_eq_mul, hALow7] at hLow
  have hSplit := sum_sdiff (f := fun x => G.degree x) (show A ∩ H ⊆ A from inter_subset_left)
  rw [sdiff_inter_self_left, hAH, sum_singleton, huDegree] at hSplit
  change 22 ≤ ((univ \ A).filter fun y => (A.filter (G.Adj y)).card = 1).card
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_leaf_private_lower
end Erdos151.Order67
