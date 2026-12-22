import Order67PEmptyFourIsolatedTenSixTerminal

/-! Degree-two cuts exclude the isolated-four-hub (10,6) profile. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_isolated_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hb : bareDegree G u = 10) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let D := X.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  let C := X.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  have hIso := noP_four_no_mixed_isolation hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed
  have huX : u ∈ X := mem_sdiff.mpr ⟨hu,fun h => by have := (mem_filter.mp h).2; omega⟩
  have huD : u ∈ D := mem_filter.mpr ⟨huX,hb,hu6⟩
  have hX9 : X.card = 9 := by
    change (H \ U).card = 9
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 4 from hCount]
  have hDS : D ⊆ X := filter_subset _ _
  have hCS : C ⊆ X := filter_subset _ _
  have hDC : Disjoint D C := disjoint_left.mpr fun x hx hy => by
    have h1 := (mem_filter.mp hx).2.1
    have h2 := (mem_filter.mp hy).2.1
    omega
  have hParts : D.card + C.card ≤ 9 := by
    rw [←card_union_of_disjoint hDC,←hX9]
    exact card_le_card (union_subset hDS hCS)
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw1,hw2⟩ => h.2 ⟨w,hw2,hw1⟩⟩
  have hTri {a b c : Fin 67} (hab : Bare G a b) (hac : Bare G a c) (hbc : Bare G b c) : False :=
    hab.2 ⟨c,hac.1.symm,hbc.1.symm⟩
  have hDShape (x : Fin 67) (hx : x ∈ D) :
      let N := H.filter (Bare G x)
      (N ∩ D).card = 2 ∧ (∀ z ∈ N, z ∈ D ∨ z ∈ C) ∧
        (∀ z ∈ X, z ≠ x → ¬ Bare G x z → bareContacts G N z = 2) := by
    obtain ⟨hxX,hb10,hs6⟩ := mem_filter.mp hx
    have hxH := (mem_sdiff.mp hxX).1
    obtain ⟨hN,hP',hCut⟩ :=
      noP_four_isolated_ten_six_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hxH hs6 hb10
    refine ⟨hN,?_,hCut⟩
    intro z hz
    rcases hP' z hz with hD | hC
    · exact Or.inl hD
    · obtain ⟨hzH,hxz⟩ := mem_filter.mp hz
      exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzH,fun hzU =>
        hIso z hzH (mem_filter.mp hzU).2 x hxH hxz.1.symm⟩,hC⟩)
  have hDrow (x : Fin 67) (hx : x ∈ D) : bareContacts G D x = 2 := by
    have hh := (hDShape x hx).1
    have he : D.filter (Bare G x) = H.filter (Bare G x) ∩ D := by
      ext y
      simp only [mem_filter,mem_inter]
      constructor
      · exact fun ⟨hy,hxy⟩ => ⟨⟨(mem_sdiff.mp (hDS hy)).1,hxy⟩,hy⟩
      · exact fun ⟨hy,hD⟩ => ⟨hD,hy.2⟩
    change (D.filter (Bare G x)).card = 2
    rw [he]
    exact hh
  have hCfromD (x : Fin 67) (hx : x ∈ D) : bareContacts G C x = 2 := by
    let N := H.filter (Bare G x)
    have hN4 : N.card = 4 := by
      obtain ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) x
      obtain ⟨_,hb10,hs6⟩ := mem_filter.mp hx
      change bareContacts G H x = 4
      omega
    have hG' := (hDShape x hx).2.1
    change (∀ z ∈ N, z ∈ D ∨ z ∈ C) at hG'
    have hPart := card_sdiff_add_card_inter N D
    have he : N \ D = C.filter (Bare G x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨hyN,hyD⟩ := mem_sdiff.mp hy
        exact mem_filter.mpr ⟨(hG' y hyN).resolve_left hyD,(mem_filter.mp hyN).2⟩
      · intro hy
        obtain ⟨hyC,hxy⟩ := mem_filter.mp hy
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (hCS hyC)).1,hxy⟩,
          fun hyD => disjoint_left.mp hDC hyD hyC⟩
    have hNd := (hDShape x hx).1
    change (N ∩ D).card = 2 at hNd
    rw [he,hN4,hNd] at hPart
    change (C.filter (Bare G x)).card = 2
    omega
  have hBasic (x : Fin 67) (hx : x ∈ C) : bareContacts G D x ≤ 2 := by
    obtain ⟨hxX,hb9,hs7⟩ := mem_filter.mp hx
    obtain ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) x
    have hh : bareContacts G D x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ (hDS.trans sdiff_subset))
    omega
  have hCount (n : ℕ) (hCap : ∀ x ∈ C, bareContacts G D x ≤ n) :
       D.card * 2 ≤ C.card * n := by
    have hr := sum_congr (s₁ := D) rfl hCfromD
    have hs := sum_le_sum hCap
    rw [sum_bareContacts_comm D C,sum_const,smul_eq_mul] at hr
    rw [sum_const,smul_eq_mul,hr] at hs
    exact hs
  have hD4 : D.card ≤ 4 := by have := hCount 2 hBasic; omega
  have hCapOne (w : Fin 67) (hw : w ∈ C) : bareContacts G D w ≤ 1 := by
    by_contra! hnot
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (D.filter (Bare G w)).card from hnot)
    obtain ⟨hxD,hwx⟩ := mem_filter.mp hx
    obtain ⟨hyD,hwy⟩ := mem_filter.mp hy
    have hnxy : ¬ Bare G x y := fun h => hTri hwx hwy h
    let Q := (D.erase x).erase y
    have hQC : Q.card ≤ 2 := by
      change ((D.erase x).erase y).card ≤ 2
      rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hyD⟩),card_erase_of_mem hxD]
      omega
    have hSubX : D.filter (Bare G x) ⊆ Q := fun z hz => by
      obtain ⟨hzD,hxz⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨fun he => hnxy (he ▸ hxz),mem_erase.mpr ⟨hxz.1.ne.symm,hzD⟩⟩
    have hSubY : D.filter (Bare G y) ⊆ Q := fun z hz => by
      obtain ⟨hzD,hyz⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨hyz.1.ne.symm,mem_erase.mpr ⟨fun he => hnxy (hSymm (he ▸ hyz)),hzD⟩⟩
    have hEqX := eq_of_subset_of_card_le hSubX (hQC.trans (hDrow x hxD).ge)
    have hEqY := eq_of_subset_of_card_le hSubY (hQC.trans (hDrow y hyD).ge)
    let N := H.filter (Bare G x)
    have hRow := (hDShape x hxD).2.2 y (hDS hyD) hxy.symm hnxy
    change (N.filter (Bare G y)).card = 2 at hRow
    have hSub : insert w (D.filter (Bare G x)) ⊆ N.filter (Bare G y) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (hCS hw)).1,hSymm hwx⟩,hSymm hwy⟩
      · obtain ⟨hzD,hxz⟩ := mem_filter.mp hz
        have hz' := hz
        rw [hEqX,←hEqY] at hz'
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (hDS hzD)).1,hxz⟩,(mem_filter.mp hz').2⟩
    have hh := card_le_card hSub
    rw [card_insert_of_notMem (fun h => disjoint_left.mp hDC (mem_filter.mp h).1 hw)] at hh
    change bareContacts G D x + 1 ≤ _ at hh
    have hTwo := hDrow x hxD
    omega
  have hD3 : D.card ≤ 3 := by have := hCount 1 hCapOne; omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < (D.filter (Bare G u)).card by
    change 1 < bareContacts G D u
    rw [hDrow u huD]
    decide)
  obtain ⟨hxD,hux⟩ := mem_filter.mp hx
  obtain ⟨hyD,huy⟩ := mem_filter.mp hy
  have hSub : ({u,x,y} : Finset (Fin 67)) ⊆ D :=
    insert_subset huD (insert_subset hxD (singleton_subset_iff.mpr hyD))
  have he : D = {u,x,y} := by
    symm
    apply eq_of_subset_of_card_le hSub
    have he : ({u,x,y} : Finset (Fin 67)).card = 3 := by simp [hux.1.ne,huy.1.ne,hxy]
    omega
  have hRowSub : D.filter (Bare G x) ⊆ {u} := by
    intro z hz
    obtain ⟨hzD,hxz⟩ := mem_filter.mp hz
    rw [he] at hzD
    simp only [mem_insert,mem_singleton] at hzD
    rcases hzD with rfl | rfl | rfl
    · exact mem_singleton_self _
    · exact (hxz.1.ne rfl).elim
    · exact (hTri hux huy hxz).elim
  have hl := card_le_card hRowSub
  change bareContacts G D x ≤ 1 at hl
  have hTwo := hDrow x hxD
  omega

#print axioms noP_four_isolated_no_ten_six
end Erdos151.Order67.ThirteenHighThirteen