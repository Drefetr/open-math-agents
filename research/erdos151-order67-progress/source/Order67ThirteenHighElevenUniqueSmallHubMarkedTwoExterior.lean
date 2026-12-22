import Order67ThirteenHighElevenUniqueSmallHubMarkedOneExterior
/-! Two selected exterior highs cannot occur in a marked eleven-set. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_eleven_two_exterior
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvp : Bare G p v) (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card ≤ 6) (hLow : 4 ≤ bareContacts G (J \ H) v)
    (hpJ : p ∉ J) (hTwo : (J ∩ (H \ insert p (H.filter (Bare G p)))).card = 2) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let V := J ∩ W
  let U := T \ W
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hWle : W.card ≤ 3 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    have hWCard : W.card + S.card + 1 = 13 := by
      dsimp [W]
      rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
      omega
    omega
  have hV2 : V.card = 2 := hTwo
  have hWLost : (W \ J).card ≤ 1 := by
    have hh := card_sdiff_add_card_inter W J
    have heq : (W ∩ J).card = V.card := by simp [V,inter_comm]
    omega
  have hUsub : U ⊆ J ∩ S := by
    intro x hx
    obtain ⟨hxT,hxW⟩ := mem_sdiff.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxT
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    have hxS : x ∈ S := by
      by_contra hn
      exact hxW (mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hn⟩)
    exact mem_inter.mpr ⟨hxJ,hxS⟩
  have hIndS : G.IsIndepSet S := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) p
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have hUC : ∀ x ∈ U, bareDegree G x ≤ 8 := by
    intro x hx
    have hxJS := hUsub hx
    have hxJ := (mem_inter.mp hxJS).1
    have hxS := (mem_inter.mp hxJS).2
    have hxH := (mem_filter.mp hxS).1
    have hxp := (mem_filter.mp hxS).2.1.ne.symm
    have hSub : H.filter (Bare G x) ⊆ insert p (W \ J) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      by_cases hyp : y = p
      · exact mem_insert.mpr (Or.inl hyp)
      · have hyS : y ∉ S := fun hyS => hIndS hxS hyS hxy.1.ne hxy.1
        have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH,fun h => (mem_insert.mp h).elim hyp hyS⟩
        have hyJ : y ∉ J := fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1
        exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyW,hyJ⟩)
    have hCount := (card_le_card hSub).trans (card_insert_le _ _)
    obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) x
    rw [hrow] at hcut
    change (H.filter (Bare G x)).card + spokes G H x = bareDegree G x at hcut
    have hc := c.spokesCap x hxH
    have hn8 : spokes G H x ≠ 8 := by
      intro he
      have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hxH,he⟩⟩
      omega
    have hMax := hUnique x hxH hxp
    have hn10 := rank_eleven_unique_small_hub_no_old_ten c hH hAlpha hpH hp11 hp2 hUnique hxS
    have hnA : bareDegree G x = 9 → spokes G H x ≠ 7 := fun hb hc =>
      rank_eleven_unique_small_hub_no_old_A c hH hAlpha hpH hp11 hp2 hUnique hxS hb hc
    omega
  have hVC : ∀ x ∈ V, bareDegree G x ≤ 10 := by
    intro x hx
    have hxW := (mem_inter.mp hx).2
    have hxH := (mem_sdiff.mp hxW).1
    have hxp : x ≠ p := fun he => (mem_sdiff.mp hxW).2 (he ▸ mem_insert_self _ _)
    exact hUnique x hxH hxp
  have hUSum : (∑ x ∈ U, bareDegree G x) ≤ 8 * U.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := U) hUC
  have hVSum : (∑ x ∈ V, bareDegree G x) ≤ 10 * V.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := V) hVC
  have hVsub : V ⊆ T := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).1⟩
  have hTV : T ∩ W = V := by ext x; simp [T,V,W,S,and_assoc,and_left_comm,and_comm]
  have hHigh := sum_sdiff (f := bareDegree G) hVsub
  have hTV' : T \ V = U := by
    ext x
    simp only [U,V,T,mem_sdiff,mem_inter]
    tauto
  rw [hTV'] at hHigh
  have hUCard := card_sdiff_add_card_inter T W
  rw [hTV] at hUCard
  change U.card + V.card = T.card at hUCard
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  rw [hJ11] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 55 + 3 * T.card + 4 := by omega
  have hP : T.card - 2 ≤ bareContacts G J p := by
    have hsub : U ⊆ J.filter (Bare G p) := by
      intro x hx
      have hxJS := hUsub hx
      exact mem_filter.mpr ⟨(mem_inter.mp hxJS).1,(mem_filter.mp (mem_inter.mp hxJS).2).2⟩
    have hh := card_le_card hsub
    change U.card ≤ bareContacts G J p at hh
    omega
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hV : 4 ≤ bareContacts G J v := by
    have hh := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : J \ H ⊆ J))
    change bareContacts G (J \ H) v ≤ bareContacts G J v at hh
    omega
  have hpv : p ≠ v := hvp.1.ne
  have hPair : ({p,v} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩))
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpv),sum_singleton] at hEx
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  change T.card ≤ 6 at hWidth
  omega
#print axioms rank_eleven_unique_small_hub_no_leaf_eleven_two_exterior
end Erdos151.Order67
