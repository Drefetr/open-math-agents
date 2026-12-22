import Order67ThirteenHighElevenZeroUniqueFourAProbe

/-! A nine-seven spoke of the unique four-spoke hub probes an exterior triple. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_grade_eleven_nine_seven_successor_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p ≤ 4)
    (hsp : Bare G s p) (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G s) J) :
    let U := (J ∩ H).erase p
    OrdinaryLocal G J ∧ p ∈ J ∧ U.card = 3 ∧
      U ⊆ H \ insert p (H.filter (Bare G p)) ∧
      (28 ≤ ∑ x ∈ U, bareDegree G x) ∧
      (∑ x ∈ U, (7 - spokes G H x)) ≤ spokes G H p := by
  intro U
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
  have hHi : (∑ x ∈ T, bareDegree G x) ≤ 10 * T.card + 1 := by
    have hPoint : ∀ x ∈ T, bareDegree G x ≤ 10 + if x = p then 1 else 0 := by
      intro x hx
      by_cases heq : x = p
      · simp [heq,hp11]
      · simpa [heq] using hUnique x (mem_inter.mp hx).2 heq
    have h := sum_le_sum hPoint
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    simp only [sum_ite_eq'] at h
    split at h <;> omega
  have hWidth4 : T.card = 4 := by omega
  have hKeep : S ⊆ J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  have hpS : p ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsp⟩,hpH⟩
  have hpJ := hKeep hpS
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ,hpH⟩
  have hU3 : U.card = 3 := by
    change (T.erase p).card = 3
    rw [card_erase_of_mem hpT,hWidth4]
  have hUgrade := sum_erase_add T (fun x => bareDegree G x) hpT
  change (∑ x ∈ U, bareDegree G x) + bareDegree G p = _ at hUgrade
  have hL7 : (A \ H).card = 7 := by
    have h := card_sdiff_add_card_inter A H
    change _ + S.card = A.card at h
    omega
  have hLostLow := card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : A \ H ⊆ A))
  have hPartLow := card_sdiff_add_card_inter (A \ H) J
  have hLowSub : (A \ H) ∩ J ⊆ (J \ H).filter (Bare G s) := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp (mem_inter.mp hx).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxH⟩,(mem_filter.mp hxA).2⟩
  have hLowCard := card_le_card hLowSub
  change _ ≤ bareContacts G (J \ H) s at hLowCard
  have hLow : 6 ≤ bareContacts G (J \ H) s := by omega
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by rw [hEmpty]; simp
  have hBudget := rank_eleven_isolated_marked_budget c hH hIso hJ
    (mem_sdiff.mpr ⟨hsH,hsJ⟩)
  simp [hEmpty,hJ10] at hBudget
  change effective G J + bareContacts G (J \ H) s + sevenDeficit G H J ≤ 76 at hBudget
  have hDelta := sum_erase_add T (fun x => 7 - spokes G H x) hpT
  change (∑ x ∈ U, (7 - spokes G H x)) + (7 - spokes G H p) = sevenDeficit G H J at hDelta
  refine ⟨hLocal,hpJ,hU3,?_,by omega,by omega⟩
  intro x hx
  have hxT : x ∈ T := mem_of_mem_erase hx
  have hxne : x ≠ p := ne_of_mem_erase hx
  refine mem_sdiff.mpr ⟨(mem_inter.mp hxT).2,?_⟩
  intro hIn
  rcases mem_insert.mp hIn with hEq | hNbr
  · exact hxne hEq
  · exact hJ hpJ (mem_inter.mp hxT).1 hxne.symm (mem_filter.mp hNbr).2.1

#print axioms rank_eleven_zero_unique_grade_eleven_nine_seven_successor_profile
open Classical in
theorem rank_eleven_zero_unique_four_nine_seven_successor_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {s p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hsH : s ∈ H) (hs9 : bareDegree G s = 9) (hs7 : spokes G H s = 7)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hsp : Bare G s p) (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G s) J) :
    let U := (J ∩ H).erase p
    OrdinaryLocal G J ∧ p ∈ J ∧ U.card = 3 ∧
      U ⊆ H \ insert p (H.filter (Bare G p)) ∧
      28 ≤ ∑ x ∈ U, bareDegree G x
 := by
  intro U
  obtain ⟨hLocal,hpJ,hU3,hSub,hSum,_⟩ :=
    rank_eleven_zero_unique_grade_eleven_nine_seven_successor_profile
      c hH hAlpha hZero hsH hs9 hs7 hpH hp11 (Nat.le_of_eq hp4) hsp hUnique hJ hStep
  exact ⟨hLocal,hpJ,hU3,hSub,hSum⟩

end Erdos151.Order67
