import Order67ThirteenHighTwelveNoPNineMixedProbe
import Order67ThirteenHighTwelveNoPNineMixedWitness
import Order67ThirteenHighTwelveNoPMixedLeafSets
import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! Mixed terminals choose one endpoint from each bare eight-spoke pair. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare sum_outside_contacts)

open Classical in
noncomputable def noPEightPairMembers (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  let U := H.filter fun x => spokes G H x = 8
  U.filter (fun x => 0 < bareContacts G U x)

open Classical in
theorem no_p_eight_spoke_high_row_of_bare_mate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hx : x ∈ H) (hx8 : spokes G H x = 8) (hy : y ∈ H) (hxy : Bare G x y) :
    H.filter (Bare G x) = {y} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,hxy⟩))
  intro z hz
  obtain ⟨hzH,hxz⟩ := mem_filter.mp hz
  exact mem_singleton.mpr (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hx hx8 hy hzH hxy hxz.1).symm

open Classical in
theorem no_p_eight_pair_has_mate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67} (hx : x ∈ noPEightPairMembers G H) :
    ∃ y ∈ noPEightPairMembers G H, Bare G x y := by
  let U := H.filter fun z => spokes G H z = 8
  obtain ⟨hxU,hPos⟩ := mem_filter.mp hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (U.filter (Bare G x)).card from hPos)
  obtain ⟨hyU,hxy⟩ := mem_filter.mp hy
  exact ⟨y,mem_filter.mpr ⟨hyU,card_pos.mpr ⟨x,mem_filter.mpr ⟨hxU,flipBare hxy⟩⟩⟩,hxy⟩

open Classical in
theorem NineMixedProbe.pair_mate_selected_of_omitted
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v x y : Fin 67}
    (K : NineMixedProbe G H u v) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hx : x ∈ noPEightPairMembers G H) (hy : y ∈ noPEightPairMembers G H)
    (hxy : Bare G x y) (hxJ : x ∉ K.anchors) : y ∈ K.anchors := by
  obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_filter.mp hx).1
  obtain ⟨hyH,hy8⟩ := mem_filter.mp (mem_filter.mp hy).1
  have hRoot (a b : Fin 67) (ha8 : spokes G H a = 8) (ha : a ∈ H) (h : Bare G b a) : b ≠ u := by
    intro he
    have haEq := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP huH hu8 hvH ha huv
      (he ▸ h.1)
    exact hv8 (haEq.symm ▸ ha8)
  by_contra hyJ
  have hX : x ∈ (H \ K.anchors).erase u := mem_erase.mpr
    ⟨hRoot y x hy8 hyH hxy,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
  have hY : y ∈ (H \ K.anchors).erase u := mem_erase.mpr
    ⟨hRoot x y hx8 hxH (flipBare hxy),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hShort (a b : Fin 67) (ha : a ∈ H) (ha8 : spokes G H a = 8) (hb : b ∈ H)
      (hab : Bare G a b) (hbJ : b ∉ K.anchors) : 0 < nineMixedShortage G H K.anchors a := by
    have hEmpty : (K.anchors ∩ H).filter (Bare G a) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro z hz haz
      have h := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP ha ha8 hb
        (mem_inter.mp hz).2 hab haz.1
      exact hbJ (h.symm ▸ (mem_inter.mp hz).1)
    change 0 < (if spokes G H a = 8 then 1 else 2) - ((K.anchors ∩ H).filter (Bare G a)).card
    simp [ha8,hEmpty]
  exact K.no_two_short_columns hX hY hxy.1.ne.symm
    (hShort x y hxH hx8 hyH hxy hyJ) (hShort y x hyH hy8 hxH (flipBare hxy) hxJ)

#print axioms NineMixedProbe.pair_mate_selected_of_omitted

open Classical in
theorem NineMixedProbe.pair_member_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (K : NineMixedProbe G H u v) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    (noPEightPairMembers G H).card = 2 * (K.anchors ∩ noPEightPairMembers G H).card := by
  let M := noPEightPairMembers G H
  let S := K.anchors ∩ M
  have hMH : M ⊆ H := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hRow (x : Fin 67) (hx : x ∈ M) : ∃ y ∈ M, H.filter (Bare G x) = {y} ∧ Bare G x y := by
    obtain ⟨y,hy,hxy⟩ := no_p_eight_pair_has_mate hx
    exact ⟨y,hy,no_p_eight_spoke_high_row_of_bare_mate ctx hH hAlpha hP (hMH hx)
      (mem_filter.mp (mem_filter.mp hx).1).2 (hMH hy) hxy,hxy⟩
  have hOne {A : Finset (Fin 67)} {x y : Fin 67} (hAH : A ⊆ H) (hRow : H.filter (Bare G x) = {y})
      (hy : y ∈ A) (hxy : Bare G x y) : bareContacts G A x = 1 := by
    have hSub := filter_subset_filter (Bare G x) hAH
    rw [hRow] at hSub
    have h := Subset.antisymm hSub (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,hxy⟩))
    change (A.filter (Bare G x)).card = 1
    rw [h,card_singleton]
  have hL (x : Fin 67) (hx : x ∈ M \ S) : bareContacts G S x = 1 := by
    obtain ⟨hxM,hxS⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,hxyRow,hxy⟩ := hRow x hxM
    have hxJ : x ∉ K.anchors := fun h => hxS (mem_inter.mpr ⟨h,hxM⟩)
    have hyJ := K.pair_mate_selected_of_omitted ctx hH hAlpha hP huH hu8 hvH hv8 huv hxM hy hxy hxJ
    exact hOne (inter_subset_right.trans hMH) hxyRow (mem_inter.mpr ⟨hyJ,hy⟩) hxy
  have hR (x : Fin 67) (hx : x ∈ S) : bareContacts G M x = 1 := by
    obtain ⟨y,hy,hxyRow,hxy⟩ := hRow x (mem_inter.mp hx).2
    exact hOne hMH hxyRow hy hxy
  have hCount := sum_outside_contacts (H := M) (K.indep.mono (coe_subset.mpr (show S ⊆ K.anchors from inter_subset_left)))
  rw [sum_congr rfl hL,sum_congr rfl hR,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hCount
  have hSplit := card_sdiff_add_card_inter M S
  rw [inter_eq_right.mpr (show S ⊆ M from inter_subset_right)] at hSplit
  change M.card = 2 * S.card
  omega

#print axioms NineMixedProbe.pair_member_count
end Erdos151.Order67
