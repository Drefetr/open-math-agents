import Order67ThirteenHighElevenTwoIsolation
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! A seven-spoke non-isolate requires at least six selected highs in a retained XI. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_two_eights_retained_eleven_at_least_six_highs
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hs : s ∈ H) (hs7 : spokes G H s = 7)
    (hJ : G.IsIndepSet J) (hn : J.card = 11)
    (hr : 5 ≤ bareContacts G (J \ H) s) (hrAll : 7 ≤ bareContacts G J s) :
    6 ≤ (J ∩ H).card := by
  let U := isolates G H
  have hsU : s ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hsJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) s)
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hK : (J ∩ U).card ≤ 2 := (card_le_card inter_subset_right).trans_eq hTwo
  have hf : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ (ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)) hn
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hs,hsJ⟩)
  change effective G J + bareContacts G (J \ H) s + sevenDeficit G H J + 2 * U.card ≤
    5 * J.card + 26 + 3 * (J ∩ U).card + (if s ∈ U then 2 else 0) at hMark
  rw [show U.card = 2 from hTwo,if_neg hsU] at hMark
  have hCap := rank_eleven_isolated_raw_deficit_cap (I := J) c hH hAlpha hIso
  change (∑ x ∈ J, bareDegree G x) + (J ∩ U).card ≤
    5 * J.card + 4 * (J ∩ H).card + sevenDeficit G H J at hCap
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  omega

#print axioms rank_eleven_two_eights_retained_eleven_at_least_six_highs
end Erdos151.Order67
