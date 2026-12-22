import Order67ThirteenHighElevenZeroSixSpokeNineSixGeometry
import Order67ThirteenHighElevenZeroSixSpokeNineFivePure

/-! Two impure grade-nine highs cannot share a low private slot of a nine-six row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_six_spoke_nine_six_low_slot_no_two_impure_nines
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u a x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ z ∈ H, spokes G H z ≤ 6)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (ha : a ∈ bareRow G u) (haH : a ∉ H) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : OrdinaryPrivateAt G (bareRow G u) a x) (hy : OrdinaryPrivateAt G (bareRow G u) a y)
    (hxy : x ≠ y) (hx9 : bareDegree G x = 9) (hy9 : bareDegree G y = 9)
    (hxImp : ¬ PureAt G x) (hyImp : ¬ PureAt G y) : False := by
  have hFour (z : Fin 67) (hz : z ∈ H) (hz9 : bareDegree G z = 9) (hImp : ¬ PureAt G z) :
      spokes G H z ≤ 4 := by
    have hzSp := hSp z hz
    by_contra! hn
    by_cases hs : spokes G H z = 5
    · exact hImp (rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade hz hz9 hs)
    · exact hImp (rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp
        (fun w hw => (hGrade w hw).trans (Nat.le_add_right _ _)) hz hz9 (by omega))
  have hx4 := hFour x hxH hx9 hxImp
  have hy4 := hFour y hyH hy9 hyImp
  let A := bareRow G u
  by_cases hAdj : G.Adj x y
  · let S := A ∩ H
    let W := (H \ A).erase u
    let N (z : Fin 67) := H.filter (Bare G z)
    have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
    have hS3 : S.card = 3 := by
      have h := (bare_row_cut (G := G) (H := H) u).1
      change S.card + spokes G H u = bareDegree G u at h
      omega
    have hW9 : W.card = 9 := by
      have h := card_sdiff_add_card_inter H A
      rw [inter_comm H A] at h
      change (H \ A).card + S.card = H.card at h
      have hW := card_erase_add_one (mem_sdiff.mpr ⟨hu,huA⟩)
      change W.card + 1 = (H \ A).card at hW
      omega
    have hSub (z : Fin 67) (hz : OrdinaryPrivateAt G A a z) : N z ⊆ W := by
      intro q hq
      obtain ⟨hqH,hqBare⟩ := mem_filter.mp hq
      have hqA : q ∉ A := fun h => hz.2.2 q h (fun he => haH (he ▸ hqH)) hqBare.1
      have hqu : q ≠ u := fun he => (mem_filter.mp ha).2.2
        ⟨z,(he ▸ hqBare.1),hz.2.1⟩
      exact mem_erase.mpr ⟨hqu,mem_sdiff.mpr ⟨hqH,hqA⟩⟩
    have hN (z : Fin 67) (hz9 : bareDegree G z = 9) (hz4 : spokes G H z ≤ 4) : 5 ≤ (N z).card := by
      obtain ⟨h1,h2⟩ := (bare_row_cut (G := G) (H := H) z)
      rw [h2] at h1
      change (N z).card + _ = _ at h1
      omega
    have hDis : Disjoint (N x) (N y) := disjoint_bare_neighbor_filters_of_adj hAdj
    have hC := card_le_card (union_subset (hSub x hx) (hSub y hy))
    rw [card_union_of_disjoint hDis,hW9] at hC
    have hxc := hN x hx9 hx4
    have hyc := hN y hy9 hy4
    omega
  · let J := insert x (insert y (A.erase a))
    have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
    obtain ⟨hJ,hj⟩ := ordinary_private_pair_enlargement hA ha hx hy hxy hAdj
    obtain ⟨_,_,_,_,_,hD⟩ := rank_eleven_six_spoke_nine_six_step_profile
      c hH hAlpha hSp hGrade hu hu9 hu6 hJ hj
    have hp : ({x,y} : Finset (Fin 67)) ⊆ J ∩ H := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_inter.mpr ⟨mem_insert_self _ _,hxH⟩
      · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),hyH⟩
    have hSum := sum_le_sum_of_subset_of_nonneg hp (f := fun z => 6 - spokes G H z)
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hxy]),sum_singleton] at hSum
    change (∑ z ∈ J ∩ H, (6 - spokes G H z)) ≤ 3 at hD
    omega

#print axioms rank_eleven_six_spoke_nine_six_low_slot_no_two_impure_nines

open Classical in
theorem rank_eleven_six_spoke_nine_six_low_pair_requires_grade_nines
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u a x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ z ∈ H, spokes G H z ≤ 6)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (ha : a ∈ bareRow G u) (hx : OrdinaryPrivateAt G (bareRow G u) a x)
    (hy : OrdinaryPrivateAt G (bareRow G u) a y) (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    4 ≤ (((bareRow G u ∩ H).filter (fun z => bareDegree G z = 9)) ∪
      (({x,y} : Finset (Fin 67)).filter (fun z => bareDegree G z = 9))).card := by
  let A := bareRow G u
  let J := insert x (insert y (A.erase a))
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  obtain ⟨hJ,hj⟩ := ordinary_private_pair_enlargement hA ha hx hy hxy hn
  obtain ⟨_,_,_,_,hP4,_⟩ := rank_eleven_six_spoke_nine_six_step_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hj
  have hSub : (J ∩ H).filter (fun z => bareDegree G z = 9) ⊆
      ((A ∩ H).filter (fun z => bareDegree G z = 9)) ∪
        (({x,y} : Finset (Fin 67)).filter (fun z => bareDegree G z = 9)) := by
    intro z hz
    obtain ⟨hzJH,hz9⟩ := mem_filter.mp hz
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzJH
    simp only [J,mem_insert] at hzJ
    rcases hzJ with rfl | rfl | hzA
    · exact mem_union_right _ (mem_filter.mpr ⟨by simp,hz9⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨by simp,hz9⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_of_mem_erase hzA,hzH⟩,hz9⟩)
  change 4 ≤ ((J ∩ H).filter (fun z => bareDegree G z = 9)).card at hP4
  exact hP4.trans (card_le_card hSub)

#print axioms rank_eleven_six_spoke_nine_six_low_pair_requires_grade_nines
end Erdos151.Order67
