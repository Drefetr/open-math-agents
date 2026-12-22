import Order67ThirteenHighTwelveNoPNineMixedWitness

/-! A triangle meeting both sides cannot contain two eight-spoke highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_nine_two_eight_mixed_triangle_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (hwH : w ∈ H) (hw8 : spokes G H w = 8) (huv : G.Adj u v)
    (huw : G.Adj u w) (hwv : G.Adj w v) : False := by
  have hZeroU := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP huH hu8 hvH huv
    (fun h => h.2 ⟨w,huw.symm,hwv⟩)
  have hZeroW := rank_twelve_no_p_eight_spoke_nonbare_has_no_bare_high ctx hH hAlpha hP hwH hw8 hvH hwv
    (fun h => h.2 ⟨u,huw,huv⟩)
  have hNoBare {x y : Fin 67} (hZero : bareContacts G H x = 0) (hy : y ∈ H) : ¬ Bare G x y := by
    intro h
    have hPos : 0 < bareContacts G H x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,h⟩⟩
    omega
  have hvNo : ∀ t ∈ H, spokes G H t = 8 → ¬ Bare G t v := by
    intro t htH ht8 htv
    obtain ⟨T⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hvH hv8 htv.1
    have hut : u ≠ t := fun he => hNoBare hZeroU hvH (he.symm ▸ htv)
    have hwt : w ≠ t := fun he => hNoBare hZeroW hvH (he.symm ▸ htv)
    exact T.no_two_short_columns (T.omitted_column_of_adjacent_exterior huH hut huv)
      (T.omitted_column_of_adjacent_exterior hwH hwt hwv) huw.ne.symm
      (T.zero_high_contacts_short hZeroU) (T.zero_high_contacts_short hZeroW)
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 huH hu8 hvH hv8 huv
  obtain ⟨p,hpH,hpv,hp8,t,htH,ht8,htp⟩ := K.other_center_has_bare_leaf hH h9 hu8 hvH hv8
  obtain ⟨T⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 htH ht8 hpH hp8 htp.1
  have hvO : v ∈ (H \ T.anchors).erase t := mem_erase.mpr
    ⟨fun h => hv8 (h.symm ▸ ht8),mem_sdiff.mpr ⟨hvH,T.other_exterior_omitted hvH hv8 hpv.symm⟩⟩
  have hvShort := T.exterior_without_bare_leaf_is_short hv8 hvNo
  have hO : ∃ x ∈ H, spokes G H x = 8 ∧ x ∉ T.anchors ∧ bareContacts G H x = 0 := by
    by_cases h : u ∈ T.anchors
    · exact ⟨w,hwH,hw8,fun h' => T.indep h h' huw.ne huw,hZeroW⟩
    · exact ⟨u,huH,hu8,h,hZeroU⟩
  obtain ⟨x,hxH,hx8,hxJ,hxZero⟩ := hO
  have hxO : x ∈ (H \ T.anchors).erase t :=
    mem_erase.mpr ⟨fun h => hNoBare hxZero hpH (h.symm ▸ htp),mem_sdiff.mpr ⟨hxH,hxJ⟩⟩
  exact T.no_two_short_columns hvO hxO (fun he => hv8 (he ▸ hx8)) hvShort (T.zero_high_contacts_short hxZero)

#print axioms rank_twelve_no_p_nine_two_eight_mixed_triangle_impossible
end Erdos151.Order67
