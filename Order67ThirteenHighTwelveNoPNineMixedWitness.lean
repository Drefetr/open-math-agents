import Order67ThirteenHighTwelveNoPNineMixedProbe
import Order67ThirteenHighTwelveNoPTenMixedBare

/-! A nine-mark probe finds a bare leaf at another exterior high. -/
namespace Erdos151.Order67.NineMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing (flipBare)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}

open Classical in
theorem other_center_has_bare_leaf (K : NineMixedProbe G H u v)
    (hH : H.card = 13) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) :
    ∃ p ∈ H, p ≠ v ∧ spokes G H p ≠ 8 ∧ ∃ t ∈ H, spokes G H t = 8 ∧ Bare G t p := by
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let D := X.erase v
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hvH,fun h => hv8 (mem_filter.mp h).2⟩
  have hX : X.card = 4 := by
    change (H \ U).card = 4
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),show U.card = 9 from h9,hH]
  have hD : D.card = 3 := by change (X.erase v).card = 3; rw [card_erase_of_mem hvX,hX]
  obtain ⟨a,ha⟩ := card_pos.mp (by rw [hD]; decide : 0 < D.card)
  obtain ⟨b,hb,hba⟩ := exists_mem_ne (by rw [hD]; decide : 1 < D.card) a
  by_contra! hn
  have hShort (p : Fin 67) (hp : p ∈ D) : p ∈ (H \ K.anchors).erase u ∧ 0 < nineMixedShortage G H K.anchors p := by
    obtain ⟨hpv,hpX⟩ := mem_erase.mp hp
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hpX
    have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
    have hpO : p ∈ (H \ K.anchors).erase u := mem_erase.mpr
      ⟨fun he => hp8 (he.symm ▸ hu8),mem_sdiff.mpr ⟨hpH,K.other_exterior_omitted hpH hp8 hpv⟩⟩
    refine ⟨hpO,?_⟩
    by_contra h
    have hTwo : 2 ≤ bareContacts G (K.anchors ∩ H) p := by
      simp only [nineMixedShortage,if_neg hp8] at h
      omega
    obtain ⟨t,ht,hpt⟩ := rank_twelve_two_crossings_has_selected_eight K.exterior hTwo
    obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_inter.mp ht).2
    exact hn p hpH hpv hp8 t htH ht8 (flipBare hpt)
  exact K.no_two_short_columns (hShort a ha).1 (hShort b hb).1 hba (hShort a ha).2 (hShort b hb).2

open Classical in
theorem exterior_without_bare_leaf_is_short (K : NineMixedProbe G H u v)
    {p : Fin 67} (hp8 : spokes G H p ≠ 8)
    (hNo : ∀ t ∈ H, spokes G H t = 8 → ¬ Bare G t p) :
    0 < nineMixedShortage G H K.anchors p := by
  by_contra h
  have hTwo : 2 ≤ bareContacts G (K.anchors ∩ H) p := by
    simp only [nineMixedShortage,if_neg hp8] at h
    omega
  obtain ⟨t,ht,hpt⟩ := rank_twelve_two_crossings_has_selected_eight K.exterior hTwo
  obtain ⟨htH,ht8⟩ := mem_filter.mp (mem_inter.mp ht).2
  exact hNo t htH ht8 (flipBare hpt)

theorem omitted_column_of_adjacent_exterior (K : NineMixedProbe G H u v)
    {x : Fin 67} (hx : x ∈ H) (hxu : x ≠ u) (hxv : G.Adj x v) : x ∈ (H \ K.anchors).erase u :=
  mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hx,fun h => K.indep h K.exterior_selected hxv.ne hxv⟩⟩

open Classical in
theorem exterior_contacts_of_no_edge (K : NineMixedProbe G H u v) {x : Fin 67}
    (hNo : ¬ Bare G x v) :
    bareContacts G (K.anchors ∩ H) x =
      bareContacts G (K.anchors ∩ H.filter (fun t => spokes G H t = 8)) x := by
  unfold bareContacts
  congr 1
  apply Subset.antisymm
  · intro t ht
    obtain ⟨htS,hxt⟩ := mem_filter.mp ht
    obtain ⟨htJ,htH⟩ := mem_inter.mp htS
    have ht8 : spokes G H t = 8 := by
      by_contra hn
      have htX : t ∈ K.anchors ∩ (H \ H.filter (fun t => spokes G H t = 8)) :=
        mem_inter.mpr ⟨htJ,mem_sdiff.mpr ⟨htH,fun h => hn (mem_filter.mp h).2⟩⟩
      exact hNo ((mem_singleton.mp (K.exterior ▸ htX)) ▸ hxt)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨htJ,mem_filter.mpr ⟨htH,ht8⟩⟩,hxt⟩
  · exact filter_subset_filter _ (inter_subset_inter_left (filter_subset _ _))

open Classical in
theorem exterior_has_leaves_of_crossings (K : NineMixedProbe G H u v) {x : Fin 67} {r : ℕ}
    (hContact : r ≤ bareContacts G (K.anchors ∩ H) x) (hNo : ¬ Bare G x v) :
    r ≤ bareContacts G (H.filter (fun t => spokes G H t = 8)) x :=
  (K.exterior_contacts_of_no_edge hNo ▸ hContact).trans (card_le_card (filter_subset_filter _ inter_subset_right))

#print axioms other_center_has_bare_leaf

end Erdos151.Order67.NineMixedProbe
