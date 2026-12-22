import Order67PEmptyEightMixedFiveLeaves
import Order67PEmptyEightMixedLeafTerminal

/-! Transfer the one-isolate internal-pair graph to the five-leaf obstruction. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

private theorem mixed_one_pair_bare_symm {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzy, hyx⟩ => h.2 ⟨z, hyx, hzy⟩⟩

open Classical in
/-- A single isolate and an internal bare pair leave exactly five U vertices
with one external bare centre apiece. Their mixed-leaf terminals transfer to
the five-leaf discarded-spoke obstruction. -/
theorem noP_eight_mixed_one_isolate_internal_pair_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hZ1 : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareContacts G H y = 0)).card = 1)
    {u0 v0 a b : Fin 67} (hu0 : u0 ∈ H) (hu08 : spokes G H u0 = 8)
    (hv0 : v0 ∈ H) (hv0Not8 : spokes G H v0 ≠ 8) (huv0 : Bare G u0 v0)
    (ha : a ∈ H.filter fun y => spokes G H y = 8)
    (hb : b ∈ H.filter fun y => spokes G H y = 8) (hab : Bare G a b) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let Z := U.filter fun y => bareContacts G H y = 0
  let M := U.filter fun y => 0 < bareContacts G U y
  let L := U \ (Z ∪ M)
  have hU : U.card = 8 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hXH : X ⊆ H := sdiff_subset
  have hXcard : X.card = 5 := by
    rw [card_sdiff_of_subset hUH, hH, hU]
  have hZ : Z.card = 1 := hZ1
  have hMle : M.card ≤ 2 :=
    noP_eight_mixed_one_isolate_internal_mates_le_two hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hZ1 hu0 hu08 hv0 hv0Not8 huv0
  have hPairMemA : a ∈ M := by
    apply mem_filter.mpr
    refine ⟨ha, ?_⟩
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hab⟩⟩
  have hba : Bare G b a := mixed_one_pair_bare_symm hab
  have hPairMemB : b ∈ M := by
    apply mem_filter.mpr
    refine ⟨hb, ?_⟩
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hba⟩⟩
  have habNe : a ≠ b := hab.1.ne
  have hPairCard : ({a, b} : Finset (Fin 67)).card = 2 := by
    simp [habNe]
  have hMcard : M.card = 2 := by
    have hSub : {a, b} ⊆ M := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hPairMemA
      · exact hPairMemB
    have hLo := card_le_card hSub
    omega
  have hDisjointZM : Disjoint Z M := by
    apply Finset.disjoint_left.mpr
    intro x hxZ hxM
    have hx0 := (mem_filter.mp hxZ).2
    have hxPos := (mem_filter.mp hxM).2
    have hMono : bareContacts G U x ≤ bareContacts G H x :=
      card_le_card (filter_subset_filter _ hUH)
    omega
  have hZMsub : Z ∪ M ⊆ U := union_subset (filter_subset _ _) (filter_subset _ _)
  have hZMcard : (Z ∪ M).card = 3 := by
    rw [card_union_of_disjoint hDisjointZM, hZ, hMcard]
  have hLcard : L.card = 5 := by
    dsimp [L]
    rw [card_sdiff_of_subset hZMsub, hU, hZMcard]
  obtain ⟨z, hzZ⟩ := card_eq_one.mp hZ
  have hzZmem : z ∈ Z := by rw [hzZ]; simp
  have hzU : z ∈ U := (mem_filter.mp hzZmem).1

  obtain ⟨hGrade, _⟩ := noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hu0 hu08 hv0 hv0Not8 huv0.1
  have hUgrade (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) :
      bareDegree G x ≤ 9 :=
    noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
  have hLowPure := noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP
  have hMissClique (r : Fin 67) (hr : r ∈ H) (hr8 : spokes G H r = 8) :=
    noP_highs_missing_eight_low_spokes_form_clique hG hNo14 hH hLow hSpokes
      hAlpha hP hr hr8

  have hRootData (q : Fin 67) (hq : q ∈ L) :
      ∃ v ∈ X, Bare G q v ∧
        ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
          q ∉ J ∧ v ∈ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
          bareContacts G (J \ H) q = 5 ∧ L.erase q ⊆ J ∧ z ∈ J ∧
          (J ∩ Z).card = 1 ∧ (∑ x ∈ J, bareDegree G x) ≤ 88 := by
    have hqU : q ∈ U := (mem_sdiff.mp hq).1
    have hqZ : q ∉ Z := fun h => (mem_sdiff.mp hq).2 (mem_union_left _ h)
    have hqM : q ∉ M := fun h => (mem_sdiff.mp hq).2 (mem_union_right _ h)
    have hqH : q ∈ H := (mem_filter.mp hqU).1
    have hq8 : spokes G H q = 8 := (mem_filter.mp hqU).2
    have hqHpos : 0 < bareContacts G H q := by
      by_contra! hzero
      exact hqZ (mem_filter.mpr ⟨hqU, by omega⟩)
    have hqUzero : bareContacts G U q = 0 := by
      have hnot : ¬ 0 < bareContacts G U q := by
        intro hp
        exact hqM (mem_filter.mpr ⟨hqU, hp⟩)
      omega
    have hqSplit := bareContacts_partition (G := G) (I := H) (H := U) q
    rw [inter_eq_right.mpr hUH] at hqSplit
    change bareContacts G X q + bareContacts G U q = bareContacts G H q at hqSplit
    have hqXpos : 0 < bareContacts G X q := by omega
    have hHighContacts :=
      noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP hqH hq8
    have hqXle : bareContacts G X q ≤ 1 := by
      have hMono : bareContacts G X q ≤ bareContacts G H q :=
        card_le_card (filter_subset_filter _ hXH)
      omega
    have hqXeq : bareContacts G X q = 1 := by omega
    have hqXpos : 0 < (X.filter (Bare G q)).card := by
      simpa [bareContacts] using (show 0 < bareContacts G X q by omega)
    obtain ⟨v, hv⟩ := card_pos.mp hqXpos
    have hvX : v ∈ X := (mem_filter.mp hv).1
    have hqv : Bare G q v := (mem_filter.mp hv).2
    have hvH : v ∈ H := (mem_sdiff.mp hvX).1
    have hvNot8 : spokes G H v ≠ 8 := by
      intro hv8
      exact (mem_sdiff.mp hvX).2 (mem_filter.mpr ⟨hvH, hv8⟩)
    obtain ⟨J, hJ, hLocal, hvJ, hqJ, h12, ht7, hr5, hSlack, hRawLower, hCases⟩ :=
      noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hqH hq8 hvH hvNot8 hqv
    let k := (J ∩ U).card
    rcases hCases with ⟨_, hZempty⟩ | ⟨hk6, _, _, _⟩
    · have : Z = ∅ := hZempty
      rw [this] at hZ
      simp at hZ
    change (J ∩ U).card = 6 at hk6
    have hOmitCard : (U \ J).card = 2 := by
      have hPart := card_sdiff_add_card_inter U J
      rw [inter_comm U J] at hPart
      rw [hU, hk6] at hPart
      omega
    have hqOmit : q ∈ U \ J := mem_sdiff.mpr ⟨hqU, hqJ⟩
    have hPairOmit : a ∉ J ∨ b ∉ J := by
      by_cases hpa : a ∈ J
      · by_cases hpb : b ∈ J
        · exact False.elim (hJ hpa hpb hab.1.ne hab.1)
        · exact Or.inr hpb
      · exact Or.inl hpa
    have hexp : ∃ p, p ∈ U ∧ p ∉ J ∧ p ∈ M := by
      rcases hPairOmit with hpa | hpb
      · exact ⟨a, ha, hpa, hPairMemA⟩
      · exact ⟨b, hb, hpb, hPairMemB⟩
    obtain ⟨p, hpU, hpJ, hpM⟩ := hexp
    have hpNeQ : p ≠ q := by
      intro he
      exact hqM (he ▸ hpM)
    have hSubQP : ({q, p} : Finset (Fin 67)) ⊆ U \ J := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hqOmit
      · exact mem_sdiff.mpr ⟨hpU, hpJ⟩
    have hOmitEq' : {q, p} = U \ J := eq_of_subset_of_card_le hSubQP (by
      rw [card_pair hpNeQ.symm]
      exact hOmitCard.le)
    have hOmitEq : U \ J = {q, p} := hOmitEq'.symm
    have hLkeep : L.erase q ⊆ J := by
      intro x hx
      by_contra hxJ
      have hxL : x ∈ L := (mem_erase.mp hx).2
      have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨(mem_sdiff.mp hxL).1, hxJ⟩
      rw [hOmitEq] at hxO
      rcases mem_insert.mp hxO with h | h
      · exact (mem_erase.mp hx).1 h
      · have hxp := mem_singleton.mp h
        have hxM : x ∈ M := by simpa [hxp] using hpM
        exact (mem_sdiff.mp hxL).2 (mem_union_right _ hxM)
    have hzJ : z ∈ J := by
      have hzNeQ : z ≠ q := by
        intro he
        exact hqZ (he ▸ hzZmem)
      have hzp : z ≠ p := by
        intro he
        exact (Finset.disjoint_left.mp hDisjointZM) hzZmem (he ▸ hpM)
      by_contra hzJ
      have hzO : z ∈ U \ J := mem_sdiff.mpr ⟨hzU, hzJ⟩
      rw [hOmitEq] at hzO
      rcases mem_insert.mp hzO with hzq | hzp'
      · exact hzNeQ hzq
      · exact hzp (mem_singleton.mp hzp')
    have hJZ : (J ∩ Z).card = 1 := by
      have hZsub : Z ⊆ J := by
        intro x hx
        rw [hzZ] at hx
        have : x = z := mem_singleton.mp hx
        simpa [this] using hzJ
      have hEq : J ∩ Z = Z := inter_eq_right.mpr hZsub
      rw [hEq, hZ]
    have hRawUpper := noP_eight_mixed_six_raw_add_selected_isolates_le
      hLow hGrade hUgrade h12 ht7 hk6
    have hRaw : (∑ x ∈ J, bareDegree G x) ≤ 88 := by
      change (∑ x ∈ J, bareDegree G x) + (J ∩ Z).card ≤ 89 at hRawUpper
      omega
    have hNoExcess := bare_mixed_local_twelve_no_excess_off_root hG hNo14 hJ hLocal h12
      hqJ (mem_inter.mpr ⟨hvJ, hvH⟩) hqv (by omega) hRaw
    exact ⟨v, hvX, hqv, J, hJ, hLocal, hqJ, hvJ, h12, ht7, hr5,
      hLkeep, hzJ, hJZ, hRaw⟩

  let A := lows H
  have hTerminal : ∀ q ∈ L, ∃ S : Finset (Fin 67), L.erase q ⊆ S ∧
      ∀ y ∈ A, bareContacts G S y ≤ 2 := by
    intro q hq
    obtain ⟨v, hvX, hqv, J, hJ, hLocal, hqJ, hvJ, h12, ht7, hr5,
      hLkeep, hzJ, hJZ, hRaw⟩ := hRootData q hq
    refine ⟨J, hLkeep, ?_⟩
    intro y hyA
    have hyq : y ≠ q := by
      intro he
      subst y
      exact (mem_sdiff.mp hyA).2 ((mem_filter.mp (mem_sdiff.mp hq).1).1)
    exact (bare_mixed_local_twelve_no_excess_off_root hG hNo14 hJ hLocal h12
      hqJ (mem_inter.mpr ⟨hvJ, (mem_sdiff.mp hvX).1⟩) hqv (by omega) hRaw) y hyq
  have hDiscard : ∀ q ∈ L, ∃ D : Finset (Fin 67), D ⊆ A ∧ D.card ≤ 3 ∧
      (∀ y ∈ D, Bare G y q) ∧ ∀ x ∈ L.erase q, 0 < bareContacts G D x := by
    intro q hq
    obtain ⟨v, hvX, hqv, J, hJ, hLocal, hqJ, hvJ, h12, ht7, hr5,
      hLkeep, hzJ, hJZ, hRaw⟩ := hRootData q hq
    let C := A.filter (Bare G q)
    let D := C \ J
    have hq8' : bareContacts G (univ \ H) q = 8 := by
      simpa [spokes] using (mem_filter.mp (mem_sdiff.mp hq).1).2
    have hCcard : C.card = 8 := by simpa [C, A, lows, hq8']
    have hCJ : (C ∩ J).card = 5 := by
      have hEq : bareContacts G (J \ H) q = (C ∩ J).card := by
        change ((J \ H).filter (Bare G q)).card = _
        congr 1
        ext x
        simp [C, A, lows]
        tauto
      rw [← hEq, hr5]
    have hDcard : D.card = 3 := by
      have hPart := card_sdiff_add_card_inter C J
      change D.card + (C ∩ J).card = C.card at hPart
      omega
    have hDsub : D ⊆ A := sdiff_subset.trans (filter_subset _ _)
    have hClique := noP_highs_missing_eight_low_spokes_form_clique hG hNo14 hH hLow
      hSpokes hAlpha hP (mem_filter.mp (mem_sdiff.mp hq).1).1
      (mem_filter.mp (mem_sdiff.mp hq).1).2
    have hEach (x : Fin 67) (hx : x ∈ L.erase q) : 0 < bareContacts G D x := by
      have hxL := mem_of_mem_erase hx
      have hxU := (mem_sdiff.mp hxL).1
      have hxH := (mem_filter.mp hxU).1
      have hx8 := (mem_filter.mp hxU).2
      have hxJ := hLkeep hx
      have hvMiss : ∀ y ∈ C, ¬ G.Adj v y := by
        intro y hy hvy
        exact (mem_filter.mp hy).2.2 ⟨v, hqv.1.symm, hvy⟩
      have hxMeet : ∃ y ∈ C, G.Adj x y := by
        by_contra! hnone
        have hxM : x ∈ H.filter fun w => w ≠ q ∧ ∀ y ∈ C, ¬ G.Adj w y :=
          mem_filter.mpr ⟨hxH, ⟨(mem_erase.mp hx).1, hnone⟩⟩
        have hvM : v ∈ H.filter fun w => w ≠ q ∧ ∀ y ∈ C, ¬ G.Adj w y :=
          mem_filter.mpr ⟨(mem_sdiff.mp hvX).1, by
            intro he
            exact hqv.1.ne he.symm, hvMiss⟩
        have hvx : v ≠ x := by
          intro he
          exact (mem_sdiff.mp hvX).2 (he ▸ hxU)
        have hAdj := hClique v hvM x hxM hvx
        exact hJ hvJ hxJ hAdj.ne hAdj
      obtain ⟨y, hyC, hxy⟩ := hxMeet
      have hyLow : y ∉ H := (mem_sdiff.mp (mem_filter.mp hyC).1).2
      have hxyBare := hLowPure x hxH hx8 y hyLow hxy
      have hyxBare := mixed_one_pair_bare_symm hxyBare
      have hyJ : y ∉ J := by
        intro hyJ
        exact hJ hxJ hyJ hxy.ne hxy
      have hyD : y ∈ D := mem_sdiff.mpr ⟨hyC, hyJ⟩
      exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hyD, hxyBare⟩⟩
    refine ⟨D, hDsub, by rw [hDcard], ?_, hEach⟩
    · intro y hy
      exact mixed_one_pair_bare_symm ((mem_filter.mp (mem_sdiff.mp hy).1).2)
  exact five_leaves_discarded_spoke_obstruction hLcard hTerminal hDiscard

#print axioms noP_eight_mixed_one_isolate_internal_pair_impossible

end Erdos151.Order67.ThirteenHighThirteen
