import Order67PEmptyTenMixedTerminal

/-! Count the omitted nonleaves by their selected mates. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_ten_leaf_mass_and_matching
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let L := U.filter fun x => ∃ y ∈ H \ U, Bare G x y
    let V := U.filter fun x => Bare G x v
    L.card ≤ 2 + 2 * V.card ∧
      (L.card = 6 → V.card = 2 → ∀ x ∈ U \ L, ∃ y ∈ U \ L, Bare G x y) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let L := U.filter fun x => ∃ y ∈ X, Bare G x y
  let N := U \ L
  let V := U.filter fun x => Bare G x v
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
  have huL : u ∈ L := mem_filter.mpr ⟨huU,v,hvX,huv⟩
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm, fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hSize,hWidth,hK,hRetain,_,_⟩ :=
    noP_ten_mixed_terminal_profile hG hNo14 hH hLow hSpokes hAlpha hP hTotal hu hu8 hv hv8 huv.1
  have hK' : (J ∩ U).card = 6 := hK
  have hPart : (J ∩ H) \ U = {v} := by
    have he : (J ∩ H) ∩ U = J ∩ U := by
      ext x
      simp only [U,mem_inter,mem_filter]
      tauto
    have hh := card_sdiff_add_card_inter (J ∩ H) U
    rw [he,hWidth,hK'] at hh
    have hSub : ({v} : Finset (Fin 67)) ⊆ (J ∩ H) \ U :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,(mem_sdiff.mp hvX).2⟩)
    exact (eq_of_subset_of_card_le hSub (by simp only [card_singleton]; omega)).symm
  have hSat (x : Fin 67) (hx : x ∈ U) (hxu : x ≠ u) (hxJ : x ∉ J) :
      1 ≤ bareContacts G (J ∩ H) x := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hh := noP_ten_mixed_terminal_other_highs_saturated hG hNo14 hH hLow hSpokes hAlpha hP
      hTotal hu hu8 huJ hJ hLocal hSize (by omega) (by omega) x
        (mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩)
    simpa [hx8] using hh
  have hSole {x y : Fin 67} (hx : x ∈ U) (hy : y ∈ H) (hxy : Bare G x y)
      {z : Fin 67} (hz : z ∈ H) (hxz : G.Adj x z) : z = y :=
    noP_bare_high_neighbor_is_sole_ordinary_high_neighbor hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_filter.mp hx).1 (mem_filter.mp hx).2 hy hxy z hz hxz
  have hOmitted : L \ J = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxL,hxJ⟩ := mem_sdiff.mp hx
      obtain ⟨hxU,y,hyX,hxy⟩ := mem_filter.mp hxL
      by_cases he : y = v
      · exact mem_filter.mpr ⟨hxU,he ▸ hxy⟩
      have hxu : x ≠ u := by
        intro e
        subst x
        exact he (hSole huU hv huv (mem_sdiff.mp hyX).1 hxy.1)
      obtain ⟨z,hz⟩ := card_pos.mp (hSat x hxU hxu hxJ)
      obtain ⟨hzS,hxz⟩ := mem_filter.mp hz
      have hzy : z = y := hSole hxU (mem_sdiff.mp hyX).1 hxy (mem_inter.mp hzS).2 hxz.1
      subst z
      have hyJ : y ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨hzS,(mem_sdiff.mp hyX).2⟩
      rw [hPart] at hyJ
      exact (he (mem_singleton.mp hyJ)).elim
    · intro hx
      obtain ⟨hxU,hxv⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxU,v,hvX,hxv⟩,
        fun hxJ => hJ hxJ hvJ hxv.1.ne hxv.1⟩
  have hFind (x : Fin 67) (hx : x ∈ N \ J) : ∃ y ∈ J ∩ N, Bare G x y := by
    obtain ⟨hxN,hxJ⟩ := mem_sdiff.mp hx
    obtain ⟨hxU,hxL⟩ := mem_sdiff.mp hxN
    have hxu : x ≠ u := fun e => hxL (e.symm ▸ huL)
    obtain ⟨y,hy⟩ := card_pos.mp (hSat x hxU hxu hxJ)
    obtain ⟨hyS,hxy⟩ := mem_filter.mp hy
    obtain ⟨hyJ,hyH⟩ := mem_inter.mp hyS
    have hyU : y ∈ U := by
      by_contra he
      exact hxL (mem_filter.mpr ⟨hxU,y,mem_sdiff.mpr ⟨hyH,he⟩,hxy⟩)
    have hyL : y ∉ L := by
      intro h
      obtain ⟨_,z,hzX,hyz⟩ := mem_filter.mp h
      have he := hSole hyU (mem_sdiff.mp hzX).1 hyz (mem_filter.mp hxU).1 (hRev hxy).1
      exact (mem_sdiff.mp hzX).2 (he ▸ hxU)
    exact ⟨y,mem_inter.mpr ⟨hyJ,mem_sdiff.mpr ⟨hyU,hyL⟩⟩,hxy⟩
  have hExists (x : Fin 67) : ∃ y, x ∈ N \ J → y ∈ J ∩ N ∧ Bare G x y := by
    by_cases hx : x ∈ N \ J
    · obtain ⟨y,hy,hxy⟩ := hFind x hx
      exact ⟨y,fun _ => ⟨hy,hxy⟩⟩
    · exact ⟨x,fun h => (hx h).elim⟩
  choose f hf using hExists
  have hInj : Set.InjOn f (↑(N \ J) : Set (Fin 67)) := by
    intro x hx y hy he
    have hxU := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have hyU := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    have hfU := (mem_sdiff.mp (mem_inter.mp (hf x hx).1).2).1
    have hfx := hRev (hf x hx).2
    have hfy : Bare G (f x) y := he.symm ▸ hRev (hf y hy).2
    exact (hSole hfU (mem_filter.mp hxU).1 hfx (mem_filter.mp hyU).1 hfy.1).symm
  have hMatch := card_le_card_of_injOn f (fun x hx => (hf x hx).1) hInj
  have hLS : L ⊆ U := filter_subset _ _
  have hNL : N.card + L.card = U.card := card_sdiff_add_card_eq_card hLS
  have hLP := card_sdiff_add_card_inter L J
  rw [hOmitted,inter_comm L J] at hLP
  have hNP := card_sdiff_add_card_inter N J
  rw [inter_comm N J] at hNP
  have hSel : (J ∩ N).card + (J ∩ L).card = (J ∩ U).card := by
    have hDiff : (J ∩ U) \ (J ∩ L) = J ∩ N := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxJU,hxNL⟩ := mem_sdiff.mp hx
        obtain ⟨hxJ,hxU⟩ := mem_inter.mp hxJU
        exact mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxU,fun h => hxNL (mem_inter.mpr ⟨hxJ,h⟩)⟩⟩
      · intro hx
        obtain ⟨hxJ,hxN⟩ := mem_inter.mp hx
        obtain ⟨hxU,hxL⟩ := mem_sdiff.mp hxN
        exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxU⟩,fun h => hxL (mem_inter.mp h).2⟩
    rw [← hDiff]
    exact card_sdiff_add_card_eq_card (show J ∩ L ⊆ J ∩ U from
      fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hLS (mem_inter.mp hx).2⟩)
  have hU10 : U.card = 10 := hTotal
  have hMass : L.card ≤ 2 + 2 * V.card := by omega
  change L.card ≤ 2 + 2 * V.card ∧
    (L.card = 6 → V.card = 2 → ∀ x ∈ N, ∃ y ∈ N, Bare G x y)
  refine ⟨hMass, ?_⟩
  intro hL6 hV2
  have hNC : (N \ J).card = (J ∩ N).card := by omega
  have hImage : (N \ J).image f = J ∩ N := by
    have hSub : (N \ J).image f ⊆ J ∩ N := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (hf x hx).1
    exact eq_of_subset_of_card_le hSub (by rw [card_image_of_injOn hInj, hNC])
  intro x hx
  by_cases hxJ : x ∈ J
  · have hMem : x ∈ (N \ J).image f := hImage.symm ▸ mem_inter.mpr ⟨hxJ,hx⟩
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hMem
    exact ⟨y,(mem_sdiff.mp hy).1,hRev (hyx ▸ (hf y hy).2)⟩
  · obtain ⟨y,hy,hxy⟩ := hFind x (mem_sdiff.mpr ⟨hx,hxJ⟩)
    exact ⟨y,(mem_inter.mp hy).2,hxy⟩

#print axioms noP_ten_leaf_mass_and_matching

open Classical in
theorem noP_ten_leaf_mass_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let L := U.filter fun x => ∃ y ∈ H \ U, Bare G x y
    L.card ≤ 2 + 2 * (U.filter (fun x => Bare G x v)).card := by
  exact (noP_ten_leaf_mass_and_matching hG hNo14 hH hLow hSpokes hAlpha hP hTotal
    hu hu8 hv hv8 huv).1

#print axioms noP_ten_leaf_mass_bound

end Erdos151.Order67.ThirteenHighThirteen
