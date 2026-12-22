import Order67ThirteenHighElevenMultipleHubNineSevenNonlocal
/-! Two low-spoke eleven hubs cannot share a nine-seven bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_no_common_nine_seven_of_deficit_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {s p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hpH : p ∈ H) (hp4 : spokes G H p ≤ 4) (hsp : Bare G s p)
    (hqH : q ∈ H) (hsq : Bare G s q) (hpq : p ≠ q)
    (hDef8 : 8 ≤ (7 - spokes G H p) + (7 - spokes G H q)) : False := by
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hNotLocal := rank_eleven_nine_seven_bare_set_not_local c hH hAlpha hsH hs9 hs7
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step (TwelveHighUpper.bare_row_independent s) hNotLocal
  let A := bareRow G s
  let S := A ∩ H
  let T := J ∩ H
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card s).trans hs9
  have hS2 : S.card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) s).1
    change S.card + spokes G H s = bareDegree G s at h
    omega
  have hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change T.card + (S \ J).card ≤ S.card + 2 * 1 at hWidth
  have hJ10 : J.card = 10 := by
    have h := hStep.size
    change J.card = A.card + 1 at h
    omega
  have hLocal := rank_eleven_zero_nine_seven_low_spoke_successor_local
    c hH hAlpha hZero hsH hs9 hs7 hpH hp4 hsp hJ hStep
  have hEff := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  change 63 ≤ effective G J at hEff
  have hLost : (A \ J).card ≤ 1 := hStep.lost
  have hRet := card_sdiff_add_card_inter A J
  have hSub : A ∩ J ⊆ J.filter (Bare G s) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hContactCard := card_le_card hSub
  change (A ∩ J).card ≤ bareContacts G J s at hContactCard
  have hTotal : 8 ≤ bareContacts G J s := by omega
  have hsJ : s ∉ J := by
    intro hs
    have hPos : 0 < (J.filter (Bare G s)).card := by
      change 0 < bareContacts G J s
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hPos
    have hb := (mem_filter.mp hx).2
    exact hJ hs (mem_filter.mp hx).1 hb.1.ne hb.1
  have hEx := single_le_sum (s := univ \ J)
    (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hRawLower : 69 ≤ ∑ x ∈ J, bareDegree G x := by omega
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLo
  have hRawSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : T ⊆ J)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hRawSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  have hHi : (∑ x ∈ T, bareDegree G x) ≤ 11 * T.card := by
    have h := sum_le_sum (s := T) (fun x hx => (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha))
    simpa [Nat.mul_comm] using h
  have hWidth4 : T.card = 4 := by omega
  have hKeep : S ⊆ J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  have hpS : p ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsp⟩,hpH⟩
  have hqS : q ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsq⟩,hqH⟩
  have hpT : p ∈ T := mem_inter.mpr ⟨hKeep hpS,hpH⟩
  have hqT : q ∈ T := mem_inter.mpr ⟨hKeep hqS,hqH⟩
  have hL7 : (A \ H).card = 7 := by
    have hh := card_sdiff_add_card_inter A H
    change (A \ H).card + S.card = A.card at hh
    omega
  have hLostLow := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : A \ H ⊆ A))).trans hLost
  have hLowPart := card_sdiff_add_card_inter (A \ H) J
  have hLowSub : (A \ H) ∩ J ⊆ (J \ H).filter (Bare G s) := by
    intro x hx
    obtain ⟨hxL,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
  have hLowCard := card_le_card hLowSub
  change ((A \ H) ∩ J).card ≤ bareContacts G (J \ H) s at hLowCard
  have hLow : 6 ≤ bareContacts G (J \ H) s := by omega
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [card_eq_zero.mp hZero]; simp
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hsH,hsJ⟩)
  simp [card_eq_zero.mp hZero,hJ10] at hMarked
  change effective G J + bareContacts G (J \ H) s + sevenDeficit G H J ≤ 76 at hMarked
  have hDef : sevenDeficit G H J ≤ 7 := by omega
  have hPair : ({p,q} : Finset (Fin 67)) ⊆ T := by simp [insert_subset_iff,hpT,hqT]
  have hPairSum := sum_le_sum_of_subset_of_nonneg hPair (fun x hx hxnot => Nat.zero_le (7 - spokes G H x))
  change (∑ x ∈ ({p,q} : Finset (Fin 67)), (7 - spokes G H x)) ≤ sevenDeficit G H J at hPairSum
  simp [hpq] at hPairSum
  omega
#print axioms rank_eleven_no_common_nine_seven_of_deficit_eight
end Erdos151.Order67