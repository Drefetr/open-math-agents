import Order67ThirteenHighElevenUniqueSmallHubSelectedExterior
/-! The full-exterior branch of a marked eleven-set is impossible. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_eleven_full_exterior
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p = 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11) (hWidth : (J ∩ H).card ≤ 6)
    (hLow : 4 ≤ bareContacts G (J \ H) v)
    (hWJ : H \ insert p (H.filter (Bare G p)) ⊆ J) : False := by
  by_cases hpJ : p ∈ J
  · exact rank_eleven_unique_small_hub_no_eleven_p_and_full_exterior
      c hH hAlpha hpH hp11 hp2 hUnique hJ hJ11 hpJ hWJ
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let U := T \ W
  have hWind : G.IsIndepSet W := by
    intro x hx y hy
    exact hJ (hWJ hx) (hWJ hy)
  have hW3 : W.card = 3 := by
    have hS : S.card + spokes G H p = 11 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hWsubT : W ⊆ T := by
    intro x hx
    exact mem_inter.mpr ⟨hWJ hx,(mem_sdiff.mp hx).1⟩
  have hUsubS : U ⊆ J ∩ S := by
    intro x hx
    obtain ⟨hxT,hxW⟩ := mem_sdiff.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxT
    have hxp : x ≠ p := fun he => hpJ (he ▸ hxJ)
    have hxS : x ∈ S := by
      by_contra hn
      exact hxW (mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hn⟩)
    exact mem_inter.mpr ⟨hxJ,hxS⟩
  have hUC : ∀ x ∈ U, bareDegree G x ≤ 8 := by
    intro x hx
    exact rank_eleven_unique_small_hub_selected_exterior_old_grade_le_eight
      c hH hAlpha hpH hp11 (by omega) hJ hWJ x (hUsubS hx)
  have hWC : ∀ x ∈ W, bareDegree G x ≤ 9 := by
    intro x hx
    exact (rank_eleven_unique_small_hub_independent_exterior_grade_caps
      c hH hAlpha hpH hp11 hp2 hUnique hWind x hx).1
  have hUSum : (∑ x ∈ U, bareDegree G x) ≤ 8 * U.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := U) hUC
  have hWSum : (∑ x ∈ W, bareDegree G x) ≤ 9 * W.card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := W) hWC
  have hHigh := sum_sdiff (f := bareDegree G) hWsubT
  change (∑ x ∈ U, bareDegree G x) + (∑ x ∈ W, bareDegree G x) = _ at hHigh
  have hUCard := card_sdiff_add_card_inter T W
  rw [inter_eq_right.mpr hWsubT] at hUCard
  change U.card + W.card = T.card at hUCard
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  rw [hJ11] at hPart
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 55 + 3 * T.card + 3 := by omega
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)) hJ11
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hVLow : 2 ≤ bareContacts G J v - 2 := by
    have hh := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : J \ H ⊆ J))
    change bareContacts G (J \ H) v ≤ bareContacts G J v at hh
    omega
  have hvOut : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hvJ⟩
  have hV := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hvOut
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  change T.card ≤ 6 at hWidth
  have hT6 : T.card = 6 := by omega
  have hPContacts : 3 ≤ bareContacts G J p := by
    have hsub : U ⊆ J.filter (Bare G p) := by
      intro x hx
      have hxJS := hUsubS hx
      exact mem_filter.mpr ⟨(mem_inter.mp hxJS).1,(mem_filter.mp (mem_inter.mp hxJS).2).2⟩
    have hh := card_le_card hsub
    change U.card ≤ bareContacts G J p at hh
    omega
  have hpv : p ≠ v := hvp.1.ne
  have hPair : ({p,v} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩) (singleton_subset_iff.mpr hvOut)
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpv),sum_singleton] at hEx
  omega
#print axioms rank_eleven_unique_small_hub_no_leaf_eleven_full_exterior
end Erdos151.Order67
