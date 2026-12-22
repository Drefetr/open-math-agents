import Order67ThirteenHighElevenUniqueSmallHubTenSelectedContacts
/-! A marked ten cannot select the unique small hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_eleven_unique_small_hub_no_leaf_ten_p_selected
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp2 : spokes G H p ≤ 2)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (J \ H) v)
    (hpJ : p ∈ J) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let D := S.filter (fun x => spokes G H x ≠ 7)
  let T := J ∩ H
  obtain ⟨hpEq,hW3,hWJ,hWind,hSum⟩ :=
    rank_eleven_unique_small_hub_leaf_ten_p_selected_profile
      c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow hpJ
  change W.card = 3 at hW3
  have hpW : p ∉ W := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hContactSum := rank_eleven_unique_small_hub_exterior_grade_sum_contacts
    c hH hAlpha hpH hp11 hpEq hUnique hWind hSum
  change 7 ≤ ∑ x ∈ W, bareContacts G H x at hContactSum
  have hD5 : D.card ≤ 5 := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by omega)
    have hh := rank_eleven_unique_small_hub_independent_exterior_contacts
      c hH hAlpha hpH hp11 hpEq hUnique hWind hw
    exact hh.2.1
  have hContactEq (w : Fin 67) (hw : w ∈ W) : bareContacts G H w = bareContacts G D w := by
    have hSub := (rank_eleven_unique_small_hub_independent_exterior_contacts
      c hH hAlpha hpH hp11 hpEq hUnique hWind hw).1
    have hSet : H.filter (Bare G w) = D.filter (Bare G w) := by
      ext x
      simp only [mem_filter]
      exact ⟨fun hx => ⟨hSub (mem_filter.mpr hx),hx.2⟩,
        fun hx => ⟨(mem_filter.mp (mem_filter.mp hx.1).1).1,hx.2⟩⟩
    simp only [bareContacts,hSet]
  have hContactD : 7 ≤ ∑ x ∈ W, bareContacts G D x := by
    have heq : (∑ x ∈ W, bareContacts G H x) = ∑ x ∈ W, bareContacts G D x :=
      sum_congr rfl hContactEq
    omega
  have hCross : 7 ≤ ∑ x ∈ D, bareContacts G W x := by
    rw [sum_bareContacts_comm]
    exact hContactD
  have hDOut : D ⊆ univ \ J := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hpx := (mem_filter.mp hxS).2
    exact mem_sdiff.mpr ⟨mem_univ _,fun hxJ => hJ hpJ hxJ hpx.1.ne hpx.1⟩
  have hvD : v ∉ D := by
    intro h
    exact (mem_filter.mp h).2 hv7
  have hDOutOther : D ⊆ (univ \ J).erase v := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => hvD (he ▸ hx),hDOut hx⟩
  have hEach (x : Fin 67) (hx : x ∈ D) :
      bareContacts G W x ≤ (bareContacts G J x - 2) + 1 := by
    have hpx := (mem_filter.mp (mem_filter.mp hx).1).2
    have hpContact : p ∈ J.filter (Bare G x) := mem_filter.mpr ⟨hpJ,flipBare hpx⟩
    have hSub : W.filter (Bare G x) ⊆ J.filter (Bare G x) := filter_subset_filter _ hWJ
    have hpNot : p ∉ W.filter (Bare G x) := fun h => hpW (mem_filter.mp h).1
    have hInsert : insert p (W.filter (Bare G x)) ⊆ J.filter (Bare G x) := insert_subset hpContact hSub
    have hh := card_le_card hInsert
    rw [card_insert_of_notMem hpNot] at hh
    change bareContacts G W x + 1 ≤ bareContacts G J x at hh
    omega
  have hExD : 2 ≤ ∑ x ∈ D, (bareContacts G J x - 2) := by
    have hh := sum_le_sum (s := D) hEach
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hh
    omega
  have hExOther := sum_le_sum_of_subset_of_nonneg (s := D) (t := (univ \ J).erase v)
    (f := fun x => bareContacts G J x - 2) hDOutOther (fun _ _ _ => Nat.zero_le _)
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hLowSet : (J \ H).filter (Bare G v) ⊆ J.filter (Bare G v) :=
    filter_subset_filter _ sdiff_subset
  have hpContact : p ∈ J.filter (Bare G v) := mem_filter.mpr ⟨hpJ,flipBare hvp⟩
  have hpNotLow : p ∉ (J \ H).filter (Bare G v) := by
    intro h
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 hpH
  have hInsert : insert p ((J \ H).filter (Bare G v)) ⊆ J.filter (Bare G v) :=
    insert_subset hpContact hLowSet
  have hRet := card_le_card hInsert
  rw [card_insert_of_notMem hpNotLow] at hRet
  change bareContacts G (J \ H) v + 1 ≤ bareContacts G J v at hRet
  have hExSplit := sum_erase_add (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hLocal := rank_eleven_unique_small_hub_leaf_ten_local
    c hH hAlpha hpH hp11 hp2 hUnique hvH hvp hJ hJ10 hWidth hLow
  have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hTW : T = insert p W := by
    have hSub : insert p W ⊆ T := insert_subset (mem_inter.mpr ⟨hpJ,hpH⟩)
      (fun x hx => mem_inter.mpr ⟨hWJ hx,(mem_sdiff.mp hx).1⟩)
    have hCard : (insert p W).card = 4 := by rw [card_insert_of_notMem hpW,hW3]
    exact eq_of_subset_of_card_le hSub (by change T.card ≤ 4 at hWidth; omega) |>.symm
  have hHigh : (∑ x ∈ T, bareDegree G x) ≤ 38 := by
    rw [hTW,sum_insert hpW,hp11]
    have hh := sum_le_sum (s := W) (f := bareDegree G) (g := fun _ => 9) (by
      intro x hx
      exact (rank_eleven_unique_small_hub_independent_exterior_grade_caps
        c hH hAlpha hpH hp11 hpEq hUnique hWind x hx).1)
    have hWC : (∑ x ∈ W, bareDegree G x) ≤ 27 := by simpa [hW3] using hh
    omega
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + T.card = J.card at hPart
  have hT4 : T.card = 4 := by rw [hTW,card_insert_of_notMem hpW,hW3]
  have hL6 : (J \ H).card = 6 := by omega
  have hLo : (∑ x ∈ J \ H, bareDegree G x) ≤ 30 := by
    have hh := sum_le_sum (s := J \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    simpa [hL6] using hh
  have hSplit := sum_sdiff (f := bareDegree G) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  omega
#print axioms rank_eleven_unique_small_hub_no_leaf_ten_p_selected
end Erdos151.Order67
