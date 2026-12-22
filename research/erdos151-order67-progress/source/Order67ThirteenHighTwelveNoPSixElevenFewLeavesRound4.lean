import Order67ThirteenHighTwelveNoPSixBareMixedTerminalRound4

/-! A degree-eleven five-spoke high cannot have at most one marked bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open Classical in
theorem rank_twelve_no_p_six_eleven_five_few_leaves_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv11 : bareDegree G v = 11) (hv5 : spokes G H v = 5)
    (hLeaf : (bareRow G v ∩ H.filter (fun y => spokes G H y = 8)).card ≤ 1) : False := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J,m,hJ,hLocal,hChain,hSize,hWidth,hLow,hTot⟩ :=
    rank_twelve_bare_row_local_successor_profile (H := H) v
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hm : m ≤ 1 := by omega
  have hUK := enlargement_chain_high_count (H := U) hChain
  change (J ∩ U).card + ((bareRow G v ∩ U) \ J).card ≤ (bareRow G v ∩ U).card + 2 * m at hUK
  change (bareRow G v ∩ U).card ≤ 1 at hLeaf
  have hk : (J ∩ U).card ≤ 1 + 2 * m := by omega
  have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hBudget {f : ℕ} (hf : f ≤ effective G J) :=
    rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hvH hvJ hf
  rcases (show m = 0 ∨ m = 1 by omega) with h0 | h1
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal (by omega)
    have hh := hBudget hf
    change 74 + U.card + bareContacts G (J \ H) v + _ + _ + _ ≤
      5 * J.card + 26 + (if spokes G H v = 8 then 1 else 0) + 2 * (J ∩ U).card at hh
    rw [if_neg (show spokes G H v ≠ 8 by omega),show U.card = 6 from h6] at hh
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal (by omega)
    have hh := hBudget hf
    change 84 + U.card + bareContacts G (J \ H) v + _ + _ + _ ≤
      5 * J.card + 26 + (if spokes G H v = 8 then 1 else 0) + 2 * (J ∩ U).card at hh
    rw [if_neg (show spokes G H v ≠ 8 by omega),show U.card = 6 from h6] at hh
    omega

#print axioms rank_twelve_no_p_six_eleven_five_few_leaves_impossible_round4
end Erdos151.Order67
