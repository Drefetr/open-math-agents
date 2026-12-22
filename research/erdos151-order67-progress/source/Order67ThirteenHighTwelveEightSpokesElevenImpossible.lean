import Order67ThirteenHighTwelveEightTenTerminal

/-! At rank twelve no independent eleven can retain eight low bare neighbors of a high. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (effective)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_with_eight_low_spokes_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 8 ≤ bareContacts G (I \ H) v) : False := by
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hSize := (enlargement_chain_bounds hChain).1
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let L := (I \ H).filter (Bare G v)
  have hKeep := enlargement_chain_retains_lows hChain (empty_subset _)
    (show L ⊆ I from (filter_subset _ _).trans sdiff_subset)
    (show Disjoint (∅ : Finset (Fin 67)) L by simp)
  simp at hKeep
  change 8 ≤ L.card at hRet
  have hRetJ := card_le_card (show L ∩ J ⊆ (J \ H).filter (Bare G v) from by
    intro x hx
    obtain ⟨hxL,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxI,hvx⟩ := mem_filter.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxI).2⟩,hvx⟩)
  change (L ∩ J).card ≤ bareContacts G (J \ H) v at hRetJ
  have hL : bareContacts G (J \ H) v ≤ (J \ H).card := card_le_card (filter_subset _ _)
  have hCuts := card_sdiff_add_card_inter J H
  have hvJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  rcases (show J.card = 11 ∨ J.card = 12 by omega) with h11 | h12
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h11
    have hCap := independent_bare_sum_high_low_cap ctx.lowGrade (I := J) (r := 12)
      (fun x _ => (bare_degree_le_independence_number G x).trans hAlpha.le)
    omega
  · have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h12
    have hMark := ctx.marked_budget hJ (mem_sdiff.mpr ⟨hv,hvJ⟩)
    rw [hH,h12] at hMark
    have hRawCap := rank_twelve_eight_raw_deficit_bound (I := J) ctx hAlpha
    omega

#print axioms rank_twelve_eleven_with_eight_low_spokes_impossible
end Erdos151.Order67
