import Order67ThirteenHighElevenMultipleHubTenSixLocal
/-! Two low-spoke eleven hubs cannot both meet a (10,6) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open Classical in
theorem rank_eleven_ten_six_no_two_small_eleven_neighbors
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p ≤ 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq3 : spokes G H q ≤ 3)
    (hpq : p ≠ q) (hsH : s ∈ H) (hs10 : bareDegree G s = 10)
    (hs6 : spokes G H s = 6) (hsp : Bare G s p) (hsq : Bare G s q) : False := by
  let A := bareRow G s
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent s
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card s).trans hs10
  have hsA : s ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hLocal := rank_eleven_ten_six_with_eleven_neighbor_local c hH hAlpha hpH hp11 hsH hs10 hs6 hsp
  have hEff : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hAind hLocal hA10
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp (rank_eleven_no_eight_spokes c hH hAlpha)
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [hEmpty]; simp
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hAind (mem_sdiff.mpr ⟨hsH,hsA⟩)
  have hLow : bareContacts G (A \ H) s = 6 := by
    have hh : bareContacts G (A \ H) s = spokes G H s := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [A, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  change effective G A + bareContacts G (A \ H) s + sevenDeficit G H A +
      2 * (isolates G H).card ≤ 5 * A.card + 26 + 3 * (A ∩ isolates G H).card +
        (if s ∈ isolates G H then 2 else 0) at hMarked
  rw [hA10,hEmpty,hLow] at hMarked
  simp at hMarked
  have hDef : sevenDeficit G H A ≤ 7 := by omega
  have hpAH : p ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsp⟩,hpH⟩
  have hqAH : q ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsq⟩,hqH⟩
  have hPair : ({p,q} : Finset (Fin 67)) ⊆ A ∩ H := by simp [insert_subset_iff,hpAH,hqAH]
  have hSum := sum_le_sum_of_subset_of_nonneg hPair (fun x hx hxnot => Nat.zero_le (7 - spokes G H x))
  change (∑ x ∈ ({p,q} : Finset (Fin 67)), (7 - spokes G H x)) ≤ sevenDeficit G H A at hSum
  simp [hpq] at hSum
  omega
#print axioms rank_eleven_ten_six_no_two_small_eleven_neighbors
end Erdos151.Order67
