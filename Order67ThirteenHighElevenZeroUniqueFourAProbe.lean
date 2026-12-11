import Order67ThirteenHighElevenZeroTenSixRows

/-! A nine-seven row seeing a four-spoke high has no two-step enlargement. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_nine_seven_two_step_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hJ : G.IsIndepSet J) (hChain : EnlargementChain (bareRow G s) J 2) :
    J.card = 11 ∧ (J ∩ H).card = 6 ∧ (bareRow G s ∩ H) ⊆ J ∧
      sevenDeficit G H J ≤ 2 ∧ 79 ≤ ∑ v ∈ J, bareDegree G v := by
  let A := bareRow G s
  let L := A \ H
  let S := A ∩ H
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card s).trans hs9
  have hS2 : S.card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) s).1
    change S.card + spokes G H s = bareDegree G s at h
    omega
  have hL7 : L.card = 7 := by
    have h := card_sdiff_add_card_inter A H
    change L.card + S.card = A.card at h
    omega
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain
  change (A \ J).card ≤ 2 at hLost
  have hJ11 : J.card = 11 := by change J.card = A.card + 2 at hSize; omega
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + (S \ J).card ≤ S.card + 2 * 2 at hWidth
  have hLowLost := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
  change (L \ J).card ≤ 2 at hLowLost
  have hLowPart := card_sdiff_add_card_inter L J
  have hLowSub : L ∩ J ⊆ (J \ H).filter (Bare G s) := by
    intro x hx
    obtain ⟨hxL,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
  have hLowCard := card_le_card hLowSub
  change (L ∩ J).card ≤ bareContacts G (J \ H) s at hLowCard
  have hLow : 5 ≤ bareContacts G (J \ H) s := by omega
  have hTotalSub : A ∩ J ⊆ J.filter (Bare G s) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
  have hTotalCard := card_le_card hTotalSub
  change (A ∩ J).card ≤ bareContacts G J s at hTotalCard
  have hTotalPart := card_sdiff_add_card_inter A J
  have hTotal : 7 ≤ bareContacts G J s := by omega
  have hsJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) s)
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬G.Adj x y := by
    rw [card_eq_zero.mp hZero]
    simp
  have hJLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hEff := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  change 74 ≤ effective G J at hEff
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hsH,hsJ⟩)
  simp [card_eq_zero.mp hZero, hJ11] at hMarked
  change effective G J + bareContacts G (J \ H) s + sevenDeficit G H J ≤ 81 at hMarked
  have hCap := rank_eleven_isolated_raw_deficit_cap (I := J) c hH hAlpha hIso
  simp [card_eq_zero.mp hZero, hJ11] at hCap
  have hEx := single_le_sum (s := univ \ J)
    (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hWidth6 : (J ∩ H).card = 6 := by omega
  have hKeep : S ⊆ J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  exact ⟨hJ11,hWidth6,hKeep,by omega,by omega⟩

#print axioms rank_eleven_zero_nine_seven_two_step_profile

open Classical in
theorem rank_eleven_zero_nine_seven_no_two_steps_of_old_deficit
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hOldDef : 3 ≤ ∑ x ∈ bareRow G s ∩ H, (7 - spokes G H x))
    (hJ : G.IsIndepSet J) (hChain : EnlargementChain (bareRow G s) J 2) : False := by
  obtain ⟨_,_,hKeep,hCap,_⟩ :=
    rank_eleven_zero_nine_seven_two_step_profile c hH hAlpha hZero hsH hs9 hs7 hJ hChain
  have hSub : bareRow G s ∩ H ⊆ J ∩ H := fun v hv =>
    mem_inter.mpr ⟨hKeep hv,(mem_inter.mp hv).2⟩
  have hDef := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
    hSub (fun _ _ _ => Nat.zero_le _)
  change _ ≤ sevenDeficit G H J at hDef
  omega

#print axioms rank_eleven_zero_nine_seven_no_two_steps_of_old_deficit

open Classical in
theorem rank_eleven_zero_nine_seven_low_spoke_no_two_steps
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hpH : p ∈ H) (hp4 : spokes G H p ≤ 4) (hsp : Bare G s p)
    (hJ : G.IsIndepSet J) (hChain : EnlargementChain (bareRow G s) J 2) : False := by
  have hpS : p ∈ bareRow G s ∩ H :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsp⟩,hpH⟩
  have hDef := single_le_sum (s := bareRow G s ∩ H)
    (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hpS
  exact rank_eleven_zero_nine_seven_no_two_steps_of_old_deficit c hH hAlpha hZero hsH hs9 hs7 (by omega) hJ hChain

#print axioms rank_eleven_zero_nine_seven_low_spoke_no_two_steps

open Classical in
theorem rank_eleven_zero_nine_seven_low_spoke_successor_local
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hpH : p ∈ H) (hp4 : spokes G H p ≤ 4) (hsp : Bare G s p)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G s) J) :
    OrdinaryLocal G J := by
  by_contra hNonlocal
  obtain ⟨K, hK, hNext⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hChain : EnlargementChain (bareRow G s) K 2 :=
    .step hStep.size hStep.lost (.step hNext.size hNext.lost (.refl K))
  exact rank_eleven_zero_nine_seven_low_spoke_no_two_steps
    c hH hAlpha hZero hsH hs9 hs7 hpH hp4 hsp hK hChain

#print axioms rank_eleven_zero_nine_seven_low_spoke_successor_local
open Classical in
theorem rank_eleven_zero_nine_seven_four_spoke_no_two_steps
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hpH : p ∈ H) (hp4 : spokes G H p = 4) (hsp : Bare G s p)
    (hJ : G.IsIndepSet J) (hChain : EnlargementChain (bareRow G s) J 2) :
    False :=
  rank_eleven_zero_nine_seven_low_spoke_no_two_steps
    c hH hAlpha hZero hsH hs9 hs7 hpH (Nat.le_of_eq hp4) hsp hJ hChain

open Classical in
theorem rank_eleven_zero_nine_seven_four_spoke_successor_local
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hpH : p ∈ H) (hp4 : spokes G H p = 4) (hsp : Bare G s p)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G s) J) :
    OrdinaryLocal G J :=
  rank_eleven_zero_nine_seven_low_spoke_successor_local
    c hH hAlpha hZero hsH hs9 hs7 hpH (Nat.le_of_eq hp4) hsp hJ hStep

end Erdos151.Order67
