import Order67ThirteenHighTwelveElevenFourPairGeometry

/-! A mixed (11,3)/(11,4) pair has a common seven-spoke high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_pair_common_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4) :
    ∃ x ∈ (bareRow G u ∩ H) ∩ (bareRow G v ∩ H),
      bareDegree G x = 9 ∧ spokes G H x = 7 := by
  let B := bareRow G u
  let U := B ∩ H
  let V := bareRow G v ∩ H
  let C := U ∩ V
  let Z := U \ C
  have hGeo := rank_twelve_eleven_four_pair_hub_geometry c hH hAlpha hSpokes
    huH hu11 hu4 hvH hvu hv11 hv4
  have huv := hGeo.1
  have hC3 : 3 ≤ C.card := hGeo.2
  have hU7 : U.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hV7 : V.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change V.card + spokes G H v = bareDegree G v at hc
    omega
  have hDef : (∑ x ∈ U, (7 - spokes G H x)) ≤ 3 :=
    (rank_twelve_eleven_four_local_row_budget c hH hAlpha hSpokes huH hu11 hu4).1
  by_contra hNone
  have hEach : ∀ x ∈ C, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxU := (mem_inter.mp hx).1
    have hxV := (mem_inter.mp hx).2
    have hxH := (mem_inter.mp hxU).2
    have hux := (mem_filter.mp (mem_inter.mp hxU).1).2
    have hvx := (mem_filter.mp (mem_inter.mp hxV).1).2
    have hs := hSpokes x hxH
    have hn : spokes G H x ≠ 7 := by
      intro he
      have hx9 := rank_twelve_seven_spokes_two_high_neighbors_degree_nine c hH hAlpha hSpokes
        huH hvH hvu hxH he hux hvx
      exact hNone ⟨ x, hx, hx9, he ⟩
    omega
  have hSumC := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSumC
  have hDefSplit := sum_sdiff (f := fun x => 7 - spokes G H x) (show C ⊆ U from inter_subset_left)
  change (∑ x ∈ Z, (7 - spokes G H x)) + (∑ x ∈ C, (7 - spokes G H x)) = _ at hDefSplit
  have hCeq : C.card = 3 := by omega
  have hDefC : (∑ x ∈ C, (7 - spokes G H x)) = 3 := by omega
  have hDefR : (∑ x ∈ Z, (7 - spokes G H x)) = 0 := by omega
  have hR7 : ∀ x ∈ Z, spokes G H x = 7 := by
    intro x hx
    have hd := single_le_sum (s := Z) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    have hxU := (mem_sdiff.mp hx).1
    have hs := hSpokes x (mem_inter.mp hxU).2
    omega
  have hC6 : ∀ x ∈ C, spokes G H x = 6 := by
    intro x hx
    have hLower := hEach x hx
    have hsumEq : (∑ x ∈ C, (7 - spokes G H x)) = ∑ _x ∈ C, (1 : Nat) := by
      simp [hCeq, hDefC]
    have hAll := (sum_eq_sum_iff_of_le hEach).mp hsumEq.symm
    have hxH := (mem_inter.mp (mem_inter.mp hx).1).2
    have hs := hSpokes x hxH
    have hh := hAll x hx
    omega
  have hUnionSub : U ∪ V ⊆ (H.erase u).erase v := by
    intro x hx
    rcases mem_union.mp hx with hxU | hxV
    · have hxH := (mem_inter.mp hxU).2
      have hux := (mem_filter.mp (mem_inter.mp hxU).1).2
      have hxu := hux.1.ne.symm
      have hxv : x ≠ v := fun he => huv (he ▸ hux)
      exact mem_erase.mpr ⟨ hxv, mem_erase.mpr ⟨ hxu, hxH ⟩ ⟩
    · have hxH := (mem_inter.mp hxV).2
      have hvx := (mem_filter.mp (mem_inter.mp hxV).1).2
      have hxv := hvx.1.ne.symm
      have hxu : x ≠ u := by
        intro he
        subst x
        exact huv ⟨ hvx.1.symm, fun ⟨ a, hua, hva ⟩ => hvx.2 ⟨ a, hva, hua ⟩ ⟩
      exact mem_erase.mpr ⟨ hxv, mem_erase.mpr ⟨ hxu, hxH ⟩ ⟩
  have hH11 : ((H.erase u).erase v).card = 11 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ hvu, hvH ⟩), card_erase_of_mem huH, hH]
  have hUnion11 : (U ∪ V).card = 11 := by
    have hh := card_union_add_card_inter U V
    change (U ∪ V).card + C.card = U.card + V.card at hh
    omega
  have hCover : U ∪ V = (H.erase u).erase v := eq_of_subset_of_card_le hUnionSub (by omega)
  have hCgrade : ∀ x ∈ C, bareDegree G x ≤ 8 := by
    intro x hx
    have hxU := (mem_inter.mp hx).1
    have hxV := (mem_inter.mp hx).2
    have hxH := (mem_inter.mp hxU).2
    have hHighSub : H.filter (Bare G x) ⊆ ({u,v} : Finset (Fin 67)) := by
      intro y hy
      have hyH := (mem_filter.mp hy).1
      have hxy := (mem_filter.mp hy).2
      by_cases hyu : y = u
      · simp [hyu]
      · by_cases hyv : y = v
        · simp [hyv]
        · have hyCovered : y ∈ U ∪ V := hCover.symm ▸ mem_erase.mpr ⟨ hyv, mem_erase.mpr ⟨ hyu, hyH ⟩ ⟩
          rcases mem_union.mp hyCovered with hyU | hyV
          · have hxB := (mem_inter.mp hxU).1
            have hyB := (mem_inter.mp hyU).1
            exact False.elim (bare_row_independent u hxB hyB hxy.1.ne hxy.1)
          · have hxB := (mem_inter.mp hxV).1
            have hyB := (mem_inter.mp hyV).1
            exact False.elim (bare_row_independent v hxB hyB hxy.1.ne hxy.1)
    have hCap := card_le_card hHighSub
    have hPair : ({u,v} : Finset (Fin 67)).card = 2 := by simp [hvu.symm]
    rw [hPair] at hCap
    change bareContacts G H x ≤ 2 at hCap
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he := (bare_row_cut (G := G) (H := H) x).2
    have hs := hC6 x hx
    omega
  have hRgrade : ∀ x ∈ Z, bareDegree G x ≤ 9 := by
    intro x hx
    have hxU := (mem_sdiff.mp hx).1
    have hc := rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp hxU).2
    have hs := hR7 x hx
    omega
  have hRCards := card_sdiff_add_card_inter U C
  have hCU : U ∩ C = C := inter_eq_right.mpr inter_subset_left
  rw [hCU, hCeq, hU7] at hRCards
  change Z.card + 3 = 7 at hRCards
  have hR4 : Z.card = 4 := by omega
  have hSumCg := sum_le_sum hCgrade
  rw [sum_const, smul_eq_mul, hCeq] at hSumCg
  have hSumRg := sum_le_sum hRgrade
  rw [sum_const, smul_eq_mul, hR4] at hSumRg
  have hSumSplit := sum_sdiff (f := fun x => bareDegree G x) (show C ⊆ U from inter_subset_left)
  change (∑ x ∈ Z, bareDegree G x) + (∑ x ∈ C, bareDegree G x) = _ at hSumSplit
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + U.card = B.card at hCards
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ U, bareDegree G x) = _ at hPart
  have huB : u ∉ B := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hvB : v ∉ B := fun hx => huv (mem_filter.mp hx).2
  have hAll : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have he : B.filter (Bare G u) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB11]
  have hVcontact : 3 ≤ bareContacts G B v := by
    have hh : C ⊆ B.filter (Bare G v) := by
      intro x hx
      have hxU := (mem_inter.mp hx).1
      have hxV := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨ (mem_inter.mp hxU).1, (mem_filter.mp (mem_inter.mp hxV).1).2 ⟩
    have hc := card_le_card hh
    change C.card ≤ bareContacts G B v at hc
    omega
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({u,v} : Finset (Fin 67))) (t := univ \ B)
    (f := fun x => bareContacts G B x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hvu.symm] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hLocal := rank_twelve_eleven_four_bare_row_local c hH hAlpha hSpokes huH hu11 (by omega)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  omega

#print axioms rank_twelve_eleven_four_pair_common_a
end Erdos151.Order67
