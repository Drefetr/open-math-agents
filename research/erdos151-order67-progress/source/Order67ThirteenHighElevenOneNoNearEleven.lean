import Order67ThirteenHighElevenOneRawEight

/-! Exclusion of a narrow near-eleven terminal at an isolated eight-spoke root. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_one_eight_no_near_eleven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    (hJ : G.IsIndepSet J) (hn : J.card = 11)
    (ht : (J ∩ H).card ≤ 6) (hr : 5 ≤ bareContacts G (J \ H) u) :
    False := by
  let U := isolates G H
  let S := J ∩ H
  let V := J ∩ U
  let δ := sevenDeficit G H J
  let B := ∑ x ∈ J, bareDegree G x
  have huH := isolates_subset hu
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hV : V.card ≤ 0 := by
    have hSub : V ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hp := card_le_card hSub
    rw [card_erase_of_mem hu,show U.card = 1 from hOne] at hp
    exact hp
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hEff : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ (ordinary_local_of_maximum_independent hJ (hn.trans hAlpha.symm)) hn
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * V.card + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 1 from hOne,if_pos hu] at hMark
  have hRaw := rank_eleven_one_eight_raw_eight_deficit (J := J) c hH hAlpha hOne hGrade hSp
  change B ≤ 5 * J.card + 3 * S.card + δ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRet := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hRet
  have hEq := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hEq
  change S.card ≤ 6 at ht
  omega

#print axioms rank_eleven_one_eight_no_near_eleven
end Erdos151.Order67
