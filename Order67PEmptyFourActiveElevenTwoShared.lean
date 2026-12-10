import Order67PEmptyFourActiveEleven
import Order67PEmptyFourTenSevenOffRoot

/-! A parent with two leaves cannot face two selected leaves of the same other parent. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_active_eleven_two_leaves_no_shared_parent
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p q a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hJ : G.IsIndepSet J) (ht : (J ∩ H).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (J ∩ U).card = 2 → p ∈ J ∩ X → q ∈ X \ J → a ∈ J ∩ X → p ≠ a →
    bareDegree G p = 11 → spokes G H p = 5 → bareContacts G U p = 2 →
    bareDegree G a = 10 → spokes G H a = 7 →
    (∀ z ∈ J ∩ U, Bare G z q) →
    (∀ z ∈ (H \ J).erase u, bareContacts G (J ∩ H) z = if z ∈ U then 1 else 2) → False := by
  intro U X hk hp hq ha hpa hp11 hp5 hpTwo ha10 ha7 hLeaves hCut
  let S := J ∩ H
  let Y := X \ J
  let Z := Y.erase q
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw1,hw2⟩ => h.2 ⟨w,hw2,hw1⟩⟩
  have hpH := (mem_sdiff.mp (mem_inter.mp hp).2).1
  have haH := (mem_sdiff.mp (mem_inter.mp ha).2).1
  obtain ⟨⟨hqH,hqU⟩,hqJ⟩ := (mem_sdiff.mp hq).imp_left mem_sdiff.mp
  have hU4 : U.card = 4 := hCount
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hX9 : X.card = 9 := by
    change (H \ U).card = 9
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hU4]
  have hY6 : Y.card = 6 := by
    have hPart := card_sdiff_add_card_inter S U
    have he : S ∩ U = J ∩ U := by ext x; simp only [S,U,mem_inter,mem_filter]; tauto
    have he' : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
    rw [he,he',hk,show S.card = 5 from ht] at hPart
    have hh := card_sdiff_add_card_inter X J
    rw [inter_comm X J,hX9] at hh
    change Y.card + (J ∩ X).card = 9 at hh
    omega
  have hZ5 : Z.card = 5 := by
    change (Y.erase q).card = 5
    rw [card_erase_of_mem hq,hY6]
  have hpq : ¬ Bare G p q := by
    intro hpq
    have hQW : q ∈ (H \ J).erase u :=
      mem_erase.mpr ⟨fun h => hqU (h ▸ huU),mem_sdiff.mpr ⟨hqH,hqJ⟩⟩
    have hRow := hCut q hQW
    rw [if_neg hqU] at hRow
    have hsub : insert p (J ∩ U) ⊆ S.filter (Bare G q) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hp).1,hpH⟩,hSymm hpq⟩
      · obtain ⟨hzJ,hzU⟩ := mem_inter.mp hz
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hzJ,(mem_filter.mp hzU).1⟩,hSymm (hLeaves z hz)⟩
    have hh := card_le_card hsub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_inter.mp hp).2).2 (mem_inter.mp h).2),hk] at hh
    change 2 + 1 ≤ bareContacts G S q at hh
    change bareContacts G S q = 2 at hRow
    omega
  let L := U.filter (Bare G p)
  have hL2 : L.card = 2 := hpTwo
  have hLU : L = U \ J := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ (mem_inter.mp hp).1 hxJ hpx.1.ne hpx.1⟩
    · have hh := card_sdiff_add_card_inter U J
      rw [inter_comm U J,hk,hU4] at hh
      omega
  let Np := H.filter (Bare G p)
  let Na := H.filter (Bare G a)
  have hNp6 : Np.card = 6 := by
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    change bareContacts G H p = 6
    omega
  have hNa3 : Na.card = 3 := by
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
    change bareContacts G H a = 3
    omega
  have hNp : Np \ U ⊆ Z := by
    intro x hx
    obtain ⟨⟨hxH,hpx⟩,hxU⟩ := (mem_sdiff.mp hx).imp_left mem_filter.mp
    exact mem_erase.mpr ⟨fun he => hpq (he ▸ hpx),mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,hxU⟩,
      fun hxJ => hJ (mem_inter.mp hp).1 hxJ hpx.1.ne hpx.1⟩⟩
  have hNap (x : Fin 67) (hx : x ∈ Na) : x ∉ U := by
    intro hxU
    obtain ⟨hxH,hax⟩ := mem_filter.mp hx
    by_cases hxJ : x ∈ J
    · exact hJ (mem_inter.mp ha).1 hxJ hax.1.ne hax.1
    · have hxL : x ∈ L := hLU.symm ▸ mem_sdiff.mpr ⟨hxU,hxJ⟩
      have hpx := (mem_filter.mp hxL).2
      exact hpa (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2 hpH (hSymm hpx) a haH hax.1.symm).symm
  have hNotQ : ¬ Bare G a q := by
    intro haq
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (J ∩ U).card by omega)
    have hAvoid := (noP_four_ten_seven_row_avoids_active_highs hG hNo14 hH hLow hSpokes hAlpha hP
      hCount haH ha7 ha10).2
    exact hAvoid q hqH haq z (mem_inter.mp hz).2 (hLeaves z hz).1.symm
  have hNa : Na ⊆ Z := by
    intro x hx
    obtain ⟨hxH,hax⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun he => hNotQ (he ▸ hax),mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hxH,hNap x hx⟩,fun hxJ => hJ (mem_inter.mp ha).1 hxJ hax.1.ne hax.1⟩⟩
  have hp4 : (Np \ U).card = 4 := by
    have he : Np ∩ U = L := by ext x; simp only [Np,L,U,mem_filter,mem_inter]; tauto
    have hh := card_sdiff_add_card_inter Np U
    rw [he,hL2,hNp6] at hh
    omega
  let R := (Np \ U) ∩ Na
  have hR2 : 2 ≤ R.card := by
    have hh := card_union_add_card_inter (Np \ U) Na
    have hu := card_le_card (union_subset hNp hNa)
    rw [hp4,hNa3] at hh
    change ((Np \ U) ∪ Na).card + R.card = 4 + 3 at hh
    omega
  obtain ⟨K,_,_,_,hUK,hKeep,_,_,hOff⟩ :=
    noP_four_ten_seven_offroot hG hNo14 hH hLow hSpokes hAlpha hP hCount haH ha7 ha10
  have hLsub : L ⊆ K.filter (Bare G p) := fun x hx =>
    mem_filter.mpr ⟨hUK (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have hRsub : R ⊆ K.filter (Bare G p) := fun x hx => by
    obtain ⟨hxP,hxA⟩ := mem_inter.mp hx
    obtain ⟨hxH,hax⟩ := mem_filter.mp hxA
    exact mem_filter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ x,hax⟩,hxH⟩),
      (mem_filter.mp (mem_sdiff.mp hxP).1).2⟩
  have hDis : Disjoint L R := disjoint_left.mpr fun x hxL hxR =>
    (mem_sdiff.mp (mem_inter.mp hxR).1).2 (mem_filter.mp hxL).1
  have hLe := card_le_card (union_subset hLsub hRsub)
  rw [card_union_of_disjoint hDis,hL2] at hLe
  change 2 + R.card ≤ bareContacts G K p at hLe
  have hh := (hOff p hpa).1
  omega

#print axioms noP_four_active_eleven_two_leaves_no_shared_parent
end Erdos151.Order67.ThirteenHighThirteen
