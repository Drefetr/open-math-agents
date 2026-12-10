import Order67PEmptyEightMixedLeafTerminal

/-! The parity obstruction for two isolated vertices in the eight-spoke class. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem two_isolates_force_unique_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ2 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 2)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∀ y ∈ H \ U, ∃! x, x ∈ U ∧ Bare G x y := by
  let U := H.filter fun y => spokes G H y = 8
  let Z := U.filter (fun y => bareContacts G H y = 0)
  have hZ : Z.card = 2 := hZ2
  obtain ⟨J,_,_,hvJ,_,_,ht,_,_,_,hCases⟩ := noP_eight_bare_mixed_leaf_terminal
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hv8 huv
  rcases hCases with ⟨_,hEmpty⟩ | ⟨hk,_,_,hInfo⟩
  · have h : Z = ∅ := hEmpty
    simp [h] at hZ
  obtain ⟨_,_,_,hCross⟩ := hInfo hZ2
  have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
  have hSX : (J ∩ H) \ U = {v} := by
    have hInt : (J ∩ H) ∩ U = J ∩ U := by
      ext x
      simp only [U,mem_inter,mem_filter]
      tauto
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    rw [hInt,ht] at hPart
    have hk' : (J ∩ U).card = 6 := hk
    have hvS : v ∈ J ∩ H := mem_inter.mpr ⟨hvJ,hv⟩
    exact (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvS,hvU⟩))
      (by rw [card_singleton]; omega)).symm
  change ∀ y ∈ H \ U, ∃! x, x ∈ U ∧ Bare G x y
  intro y hy
  obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
  have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
  have hExists : ∃ w ∈ U, Bare G w y := by
    by_cases hyv : y = v
    · exact ⟨u,mem_filter.mpr ⟨hu,hu8⟩,hyv.symm ▸ huv⟩
    have hTwo := hCross y hyH hy8 hyv
    by_contra! hn
    have hOnly : (J ∩ H).filter (Bare G y) ⊆ {v} := by
      intro x hx
      obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
      have hxU : x ∉ U := fun h =>
        hn x h ⟨hyx.1.symm,fun ⟨z,hzx,hzy⟩ => hyx.2 ⟨z,hzy,hzx⟩⟩
      exact hSX ▸ mem_sdiff.mpr ⟨hxS,hxU⟩
    have hOne := card_le_card hOnly
    rw [card_singleton] at hOne
    change bareContacts G (J ∩ H) y ≤ 1 at hOne
    omega
  obtain ⟨w,hw,hwy⟩ := hExists
  obtain ⟨hwH,hw8⟩ := mem_filter.mp hw
  refine ⟨w,⟨hw,hwy⟩,?_⟩
  intro x hx
  obtain ⟨K,_,_,_,_,_,_,_,_,_,hK⟩ := noP_eight_bare_mixed_leaf_terminal
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hwH hw8 hyH hy8 hwy
  rcases hK with ⟨_,hEmpty⟩ | ⟨_,_,_,hInfo⟩
  · have h : Z = ∅ := hEmpty
    simp [h] at hZ
  exact (hInfo hZ2).2.2.1 x hx.1 hx.2

open Classical in
theorem noP_eight_bare_mixed_at_most_one_isolate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    ((H.filter fun y => spokes G H y = 8).filter (fun y => bareContacts G H y = 0)).card ≤ 1 := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let Z := U.filter (fun y => bareContacts G H y = 0)
  change Z.card ≤ 1
  have hU : U.card = 8 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hXH : X ⊆ H := sdiff_subset
  have hX : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset hUH,hH,hU]
  obtain ⟨J,_,_,_,_,_,_,_,_,_,hCases⟩ := noP_eight_bare_mixed_leaf_terminal
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hv8 huv
  have hZle : Z.card ≤ 2 := by
    rcases hCases with ⟨_,hEmpty⟩ | ⟨_,_,hLe,_⟩
    · have h : Z = ∅ := hEmpty
      simp [h]
    · exact hLe
  by_contra! hZgt
  have hZ : Z.card = 2 := by omega
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have hUnique := two_isolates_force_unique_leaves hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hZ hu hu8 hv hv8 huv
  let L := U.filter fun x => 0 < bareContacts G X x
  have hCrossX (y : Fin 67) (hy : y ∈ X) : bareContacts G U y = 1 := by
    obtain ⟨x,⟨hx,hxy⟩,hOnly⟩ := hUnique y hy
    have hSet : U.filter (Bare G y) = {x} := by
      ext w
      simp only [mem_filter,mem_singleton]
      exact ⟨fun ⟨hw,hyw⟩ => hOnly w ⟨hw,hRev hyw⟩,fun h => h.symm ▸ ⟨hx,hRev hxy⟩⟩
    change (U.filter (Bare G y)).card = 1
    rw [hSet,card_singleton]
  have hCrossU (x : Fin 67) (hx : x ∈ U) :
      bareContacts G X x = (if x ∈ L then 1 else 0) := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hle : bareContacts G X x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ hXH)
    have hOne := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes
      hAlpha hP hxH hx8
    by_cases hp : 0 < bareContacts G X x
    · rw [if_pos (mem_filter.mpr ⟨hx,hp⟩ : x ∈ L)]
      omega
    · rw [if_neg (fun h : x ∈ L => hp (mem_filter.mp h).2)]
      omega
  have hL : L.card = 5 := by
    calc
      L.card = ∑ x ∈ U, (if x ∈ L then (1 : ℕ) else 0) := by
        rw [← sum_filter]
        have hFilt : U.filter (fun x => x ∈ L) = L := by
          ext x
          simp only [mem_filter]
          exact ⟨And.right,fun h => ⟨(mem_filter.mp h).1,h⟩⟩
        rw [hFilt]
        simp
      _ = ∑ x ∈ U, bareContacts G X x := (sum_congr rfl hCrossU).symm
      _ = ∑ x ∈ X, bareContacts G U x := sum_bareContacts_comm _ _
      _ = 5 := by rw [sum_congr rfl hCrossX]; simp [hX]
  have hLsub : L ⊆ U := filter_subset _ _
  have hZsub : Z ⊆ U := filter_subset _ _
  have hDis : Disjoint Z L := disjoint_left.mpr fun x hx hz => by
    have hle : bareContacts G X x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ hXH)
    have hp := (mem_filter.mp hz).2
    have h0 := (mem_filter.mp hx).2
    omega
  let R := U \ (Z ∪ L)
  have hR : R.card = 1 := by
    change (U \ (Z ∪ L)).card = 1
    rw [card_sdiff_of_subset (union_subset hZsub hLsub),card_union_of_disjoint hDis,hU,hZ,hL]
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < R.card)
  obtain ⟨hxU,hxOut⟩ := mem_sdiff.mp hx
  have hxZ : x ∉ Z := fun h => hxOut (mem_union_left _ h)
  have hxL : x ∉ L := fun h => hxOut (mem_union_right _ h)
  have hxpos : 0 < bareContacts G H x := by
    by_contra! h
    exact hxZ (mem_filter.mpr ⟨hxU,by omega⟩)
  obtain ⟨y,hy⟩ := card_pos.mp hxpos
  obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
  have hyU : y ∈ U := by
    by_contra h
    have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,h⟩
    exact hxL (mem_filter.mpr ⟨hxU,card_pos.mpr ⟨y,mem_filter.mpr ⟨hyX,hxy⟩⟩⟩)
  have hyZ : y ∉ Z := by
    intro h
    have hz := (mem_filter.mp h).2
    have hpos : 0 < bareContacts G H y := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hUH hxU,hRev hxy⟩⟩
    omega
  have hyL : y ∉ L := by
    intro h
    obtain ⟨w,hw⟩ := card_pos.mp (mem_filter.mp h).2
    obtain ⟨hwX,hyw⟩ := mem_filter.mp hw
    have he := noP_bare_high_neighbor_is_sole_ordinary_high_neighbor hG hNo14 hH
      hLow hSpokes hAlpha hP hyH (mem_filter.mp hyU).2 (hUH hxU) (hRev hxy)
      w (hXH hwX) hyw.1
    exact (mem_sdiff.mp hwX).2 (he.symm ▸ hxU)
  have hyR : y ∈ R := mem_sdiff.mpr ⟨hyU,fun h => (mem_union.mp h).elim hyZ hyL⟩
  have hTwo : 1 < R.card := one_lt_card.mpr ⟨x,hx,y,hyR,hxy.1.ne⟩
  omega

#print axioms noP_eight_bare_mixed_at_most_one_isolate

open Classical in
theorem noP_eight_mixed_one_isolate_internal_mates_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ1 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 1)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    (U.filter (fun x => 0 < bareContacts G U x)).card ≤ 2 := by
  let U := H.filter fun y => spokes G H y = 8
  let M := U.filter (fun x => 0 < bareContacts G U x)
  have hU : U.card = 8 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  obtain ⟨J,hJ,_,_,huJ,_,_,_,_,_,hCases⟩ := noP_eight_bare_mixed_leaf_terminal
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hv8 huv
  rcases hCases with ⟨_,hEmpty⟩ | ⟨hk,_,_,_⟩
  · rw [hEmpty,card_empty] at hZ1
    omega
  change M.card ≤ 2
  have hk' : (J ∩ U).card = 6 := hk
  have hJU := card_sdiff_add_card_inter U J
  rw [inter_comm U J,hk'] at hJU
  have huM : u ∉ M := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (mem_filter.mp h).2
    obtain ⟨hxU,hux⟩ := mem_filter.mp hx
    have he := noP_bare_high_neighbor_is_sole_ordinary_high_neighbor hG hNo14 hH
      hLow hSpokes hAlpha hP hu hu8 hv huv x (hUH hxU) hux.1
    have hvU : v ∈ U := he ▸ hxU
    exact hv8 (mem_filter.mp hvU).2
  have hOmit : (M \ J).card ≤ 1 := by
    have hSub : M \ J ⊆ (U \ J).erase u := by
      intro x hx
      obtain ⟨hxM,hxJ⟩ := mem_sdiff.mp hx
      exact mem_erase.mpr ⟨fun e => huM (e ▸ hxM),mem_sdiff.mpr ⟨(mem_filter.mp hxM).1,hxJ⟩⟩
    have hle := card_le_card hSub
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huU,huJ⟩)] at hle
    omega
  have hFind (x : Fin 67) (hx : x ∈ M ∩ J) : ∃ y ∈ M \ J, Bare G y x := by
    obtain ⟨hxM,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxU,hpos⟩ := mem_filter.mp hxM
    obtain ⟨y,hy⟩ := card_pos.mp hpos
    obtain ⟨hyU,hxy⟩ := mem_filter.mp hy
    have hyx : Bare G y x :=
      ⟨hxy.1.symm,fun ⟨z,hzy,hzx⟩ => hxy.2 ⟨z,hzx,hzy⟩⟩
    have hyM : y ∈ M := mem_filter.mpr ⟨hyU,card_pos.mpr ⟨x,mem_filter.mpr ⟨hxU,hyx⟩⟩⟩
    exact ⟨y,mem_sdiff.mpr ⟨hyM,fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1⟩,hyx⟩
  let f (x : Fin 67) : Fin 67 := if hx : x ∈ M ∩ J then (hFind x hx).choose else x
  have hf (x : Fin 67) (hx : x ∈ M ∩ J) : f x ∈ M \ J ∧ Bare G (f x) x := by
    simpa only [f,dif_pos hx] using (hFind x hx).choose_spec
  have hInj : Set.InjOn f (↑(M ∩ J) : Set (Fin 67)) := by
    intro x hx y hy he
    have hfx := hf x hx
    have hfy := hf y hy
    rw [← he] at hfy
    have hzU := (mem_filter.mp (mem_sdiff.mp hfx.1).1).1
    obtain ⟨hzH,hz8⟩ := mem_filter.mp hzU
    have hxH := hUH (mem_filter.mp (mem_inter.mp hx).1).1
    have hyH := hUH (mem_filter.mp (mem_inter.mp hy).1).1
    exact (noP_bare_high_neighbor_is_sole_ordinary_high_neighbor hG hNo14 hH hLow
      hSpokes hAlpha hP hzH hz8 hxH hfx.2 y hyH hfy.2.1).symm
  have hSelected : (M ∩ J).card ≤ (M \ J).card :=
    card_le_card_of_injOn f (fun x hx => (hf x hx).1) hInj
  have hPart := card_sdiff_add_card_inter M J
  omega

#print axioms noP_eight_mixed_one_isolate_internal_mates_le_two

open Classical in
theorem noP_eight_mixed_one_isolate_at_most_two_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ1 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 1)
    {v : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) :
    bareContacts G (H.filter fun y => spokes G H y = 8) v ≤ 2 := by
  let U := H.filter fun y => spokes G H y = 8
  have hU : U.card = 8 := hCount
  change bareContacts G U v ≤ 2
  by_contra! hMany
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < bareContacts G U v)
  obtain ⟨huU,hvu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have huv : Bare G u v := ⟨hvu.1.symm,fun ⟨z,hzu,hzv⟩ => hvu.2 ⟨z,hzv,hzu⟩⟩
  obtain ⟨J,hJ,_,hvJ,_,_,_,_,_,_,hCases⟩ := noP_eight_bare_mixed_leaf_terminal
    hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hv hv8 huv
  rcases hCases with ⟨_,hEmpty⟩ | ⟨hk,_,_,_⟩
  · rw [hEmpty,card_empty] at hZ1
    omega
  have hk' : (J ∩ U).card = 6 := hk
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J,hk'] at hPart
  have hSub : U.filter (Bare G v) ⊆ U \ J := by
    intro x hx
    obtain ⟨hxU,hvx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ hvJ hxJ hvx.1.ne hvx.1⟩
  have hLe := card_le_card hSub
  change bareContacts G U v ≤ (U \ J).card at hLe
  omega

#print axioms noP_eight_mixed_one_isolate_at_most_two_leaves

end Erdos151.Order67.ThirteenHighThirteen
