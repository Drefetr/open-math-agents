import Order67ThirteenHighTwelveNoPSixTenSevenInactiveCentersBareRound4

/-! Two inactive ten-six highs cannot be bare adjacent with only five other nonmarks. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_inactive_ten_six_bare_pair_impossible_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {d e : Fin 67}
    (hH : H.card = 13) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hdH : d ∈ H) (hd10 : bareDegree G d = 10) (hd6 : spokes G H d = 6)
    (heH : e ∈ H) (he10 : bareDegree G e = 10) (he6 : spokes G H e = 6)
    (hd0 : bareContacts G (H.filter fun y => spokes G H y = 8) d = 0)
    (he0 : bareContacts G (H.filter fun y => spokes G H y = 8) e = 0)
    (hde : Bare G d e) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let F := (X.erase d).erase e
  let P := F.filter (Bare G d)
  let Q := F.filter (Bare G e)
  have hdX : d ∈ X := mem_sdiff.mpr ⟨hdH,fun hh => by have hc := (mem_filter.mp hh).2; omega⟩
  have heX : e ∈ X := mem_sdiff.mpr ⟨heH,fun hh => by have hc := (mem_filter.mp hh).2; omega⟩
  have hdne : d ≠ e := hde.1.ne
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,show U.card = 6 from h6]
  have hF5 : F.card = 5 := by
    change ((X.erase d).erase e).card = 5
    rw [card_erase_of_mem (mem_erase.mpr ⟨hdne.symm,heX⟩),card_erase_of_mem hdX,hX7]
  have hHd : bareContacts G H d = 4 := by
    obtain ⟨hc,hr⟩ := ManyHigh.bare_row_cut (G := G) (H := H) d
    rw [hr] at hc
    omega
  have hHe : bareContacts G H e = 4 := by
    obtain ⟨hc,hr⟩ := ManyHigh.bare_row_cut (G := G) (H := H) e
    rw [hr] at hc
    omega
  have hXd : bareContacts G X d = 4 := by
    have hs := bareContacts_partition (G := G) (I := H) (H := U) d
    rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hs
    change bareContacts G X d + bareContacts G U d = bareContacts G H d at hs
    change bareContacts G U d = 0 at hd0
    omega
  have hXe : bareContacts G X e = 4 := by
    have hs := bareContacts_partition (G := G) (I := H) (H := U) e
    rw [inter_eq_right.mpr (show U ⊆ H from filter_subset _ _)] at hs
    change bareContacts G X e + bareContacts G U e = bareContacts G H e at hs
    change bareContacts G U e = 0 at he0
    omega
  have hP : P = (X.filter (Bare G d)).erase e := by
    ext x
    simp only [P,F,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨hxE,hxD,hxX⟩,hxB⟩; exact ⟨hxE,hxX,hxB⟩
    · rintro ⟨hxE,hxX,hxB⟩
      exact ⟨⟨hxE,fun hh => hxB.1.ne hh.symm,hxX⟩,hxB⟩
  have hQ : Q = (X.filter (Bare G e)).erase d := by
    ext x
    simp only [Q,F,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨hxE,hxD,hxX⟩,hxB⟩; exact ⟨hxD,hxX,hxB⟩
    · rintro ⟨hxD,hxX,hxB⟩
      exact ⟨⟨fun hh => hxB.1.ne hh.symm,hxD,hxX⟩,hxB⟩
  have hP3 : P.card = 3 := by
    rw [hP,card_erase_of_mem (mem_filter.mpr ⟨heX,hde⟩)]
    change bareContacts G X d - 1 = 3
    omega
  have hQ3 : Q.card = 3 := by
    rw [hQ,card_erase_of_mem (mem_filter.mpr ⟨hdX,flipBare hde⟩)]
    change bareContacts G X e - 1 = 3
    omega
  have hDis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hzP hzQ
    have hdz := (mem_filter.mp hzP).2
    have hez := (mem_filter.mp hzQ).2
    exact hde.2 ⟨z,hdz.1.symm,hez.1.symm⟩
  have hSub : P ∪ Q ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  have hh := card_le_card hSub
  rw [card_union_of_disjoint hDis,hP3,hQ3,hF5] at hh
  omega

open Classical in
theorem rank_twelve_no_p_six_excludes_ten_seven_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7) : False := by
  obtain ⟨d,hdH,e,heH,hde,hd10,hd6,hd0,he10,he6,he0⟩ :=
    rank_twelve_no_p_six_ten_seven_inactive_centers_bare_round4 ctx hH hAlpha hP h6 hvH hv10 hv7
  exact rank_twelve_no_p_six_inactive_ten_six_bare_pair_impossible_round4
    hH h6 hdH hd10 hd6 heH he10 he6 hd0 he0 hde

#print axioms rank_twelve_no_p_six_inactive_ten_six_bare_pair_impossible_round4
#print axioms rank_twelve_no_p_six_excludes_ten_seven_round4
end Erdos151.Order67
