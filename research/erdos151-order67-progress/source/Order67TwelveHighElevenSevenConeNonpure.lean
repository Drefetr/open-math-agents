import Order67TwelveHighElevenSevenConePair

/-! Arithmetic and degree restrictions for two nonpure low-anchor holders. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two four_clique_absurd
  enlargesIn induced_local_of_no_enlargement swap_one fiber_card_le_two
  induced_incidence_bound ordinaryContacts)
open ElevenHighThirteen (spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound center_omitted_of_positive_low_bare_contacts)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem SevenContext.nonpure_grade_nine_cost (c : SevenContext G H) {v p w : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) (hw : w ∈ H) (hwP : w ∉ pureHighs G H)
    (hw9 : bareDegree G w = 9) : 3 ≤ 7 - spokes G H w := by
  have hNo6 : spokes G H w ≠ 6 := fun he => hwP (mem_filter.mpr ⟨hw, c.grade_nine_six_pure hw hw9 he⟩)
  have hNo5 : spokes G H w ≠ 5 := fun he => hwP (mem_filter.mpr ⟨hw,
    c.grade_nine_five_pure_with_eight_seven hv hv8 hv7 hCone hw hw9 he⟩)
  have hCap := c.spokesCap w hw
  by_cases h7 : spokes G H w = 7
  · have := c.sevenGrade w hw h7
    omega
  · omega

open Classical in
theorem SevenContext.cone_mate_positive_loss (c : SevenContext G H) {v p : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) : 1 ≤ 7 - spokes G H p := by
  have hp := hCone.mate_mem
  obtain ⟨_, hpP, _, _, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have hCap := c.spokesCap p hp
  by_cases h7 : spokes G H p = 7
  · have hTop := c.sevenGrade p hp h7
    have he := hCone.mate_bare
    have hPos : 0 < bareContacts G H p := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv,
      ⟨he.1.symm, fun ⟨x,hxp,hxv⟩ => he.2 ⟨x,hxv,hxp⟩⟩⟩⟩
    have hSplit := bare_grade_spoke_split (G := G) (H := H) p
    exact (hpP (mem_filter.mpr ⟨hp, c.grade_eight_seven_pure hp (by omega) h7⟩)).elim
  · omega

open Classical in
theorem SevenContext.two_nonpure_cone_pair_partners (c : SevenContext G H) {v p x y : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) (hp8 : bareDegree G p ≤ 8)
    (hpx : p ≠ x) (hpy : p ≠ y) (hxy : x ≠ y)
    (hxP : x ∉ pureHighs G H) (hyP : y ∉ pureHighs G H) {I : Finset (Fin 67)}
    (h : ConePairTen G H p x y I) :
    ∃ a b, a ≠ b ∧ a ∈ (I ∩ H) \ {p,x,y} ∧ b ∈ (I ∩ H) \ {p,x,y} ∧
      a ∈ pureHighs G H ∧ b ∈ pureHighs G H ∧ bareDegree G a ≤ 9 ∧ bareDegree G b ≤ 9 ∧
      bareDegree G p = 8 ∧ (spokes G H p = 5 ∨ spokes G H p = 6) := by
  obtain ⟨a,b,hab,ha,hb,hGrade,hLoss⟩ := h.new_partners hpx hpy hxy
  obtain ⟨_, hpP, hPCap, _, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have hp := hCone.mate_mem
  have hA := (mem_inter.mp (mem_sdiff.mp ha).1).2
  have hB := (mem_inter.mp (mem_sdiff.mp hb).1).2
  have hX := (mem_inter.mp (h.held (mem_insert_of_mem (mem_insert_self _ _)))).2
  have hY := (mem_inter.mp (h.held (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))).2
  have hRaw := h.grade_sum
  rw [← hGrade] at hRaw
  have hDef := h.loss
  rw [← hLoss] at hDef
  have hpD := c.cone_mate_positive_loss hv hv8 hv7 hCone
  have hx9 : bareDegree G x ≤ 9 := by
    have hTop := c.highGrade x hX
    have hNot : bareDegree G x ≠ 10 := fun he => hxP (mem_filter.mpr ⟨hX, c.grade_ten_pure_of_pure_cap hPCap hX he⟩)
    omega
  have hy9 : bareDegree G y ≤ 9 := by
    have hTop := c.highGrade y hY
    have hNot : bareDegree G y ≠ 10 := fun he => hyP (mem_filter.mpr ⟨hY, c.grade_ten_pure_of_pure_cap hPCap hY he⟩)
    omega
  have hxB := c.nonpure_raw_term hX hxP
  have hyB := c.nonpure_raw_term hY hyP
  have hpB := c.nonpure_raw_term hp hpP
  have hA0 := c.highGrade a hA
  have hB0 := c.highGrade b hB
  have hAraw := c.raw_term hA
  have hBraw := c.raw_term hB
  have hA9 : bareDegree G a ≤ 9 := by
    by_contra! hBig
    have hTen : bareDegree G a = 10 := by omega
    have ha3 := c.grade_ten_spokes_le_three_with_eight_seven hv hv8 hv7 hCone hA hTen
    have hb10 : bareDegree G b ≠ 10 := fun he => by
      have := c.grade_ten_spokes_le_three_with_eight_seven hv hv8 hv7 hCone hB he
      omega
    by_cases hb9 : bareDegree G b = 9 <;> omega
  have hB9 : bareDegree G b ≤ 9 := by
    by_contra! hBig
    have hTen : bareDegree G b = 10 := by omega
    have hb3 := c.grade_ten_spokes_le_three_with_eight_seven hv hv8 hv7 hCone hB hTen
    by_cases ha9 : bareDegree G a = 9 <;> omega
  have hxCost : bareDegree G x ≤ 8 ∨ 3 ≤ 7 - spokes G H x := by
    by_cases h : bareDegree G x = 9
    · exact Or.inr (c.nonpure_grade_nine_cost hv hv8 hv7 hCone hX hxP h)
    · exact Or.inl (by omega)
  have hyCost : bareDegree G y ≤ 8 ∨ 3 ≤ 7 - spokes G H y := by
    by_cases h : bareDegree G y = 9
    · exact Or.inr (c.nonpure_grade_nine_cost hv hv8 hv7 hCone hY hyP h)
    · exact Or.inl (by omega)
  have haP : a ∈ pureHighs G H := by
    by_contra hNot
    have haBound := c.nonpure_raw_term hA hNot
    have haCost : bareDegree G a ≤ 8 ∨ 3 ≤ 7 - spokes G H a := by
      by_cases h : bareDegree G a = 9
      · exact Or.inr (c.nonpure_grade_nine_cost hv hv8 hv7 hCone hA hNot h)
      · exact Or.inl (by omega)
    rcases hxCost with hx | hx <;> rcases hyCost with hy | hy <;> rcases haCost with ha' | ha' <;> omega
  have hbP : b ∈ pureHighs G H := by
    by_contra hNot
    have hbBound := c.nonpure_raw_term hB hNot
    have hbCost : bareDegree G b ≤ 8 ∨ 3 ≤ 7 - spokes G H b := by
      by_cases h : bareDegree G b = 9
      · exact Or.inr (c.nonpure_grade_nine_cost hv hv8 hv7 hCone hB hNot h)
      · exact Or.inl (by omega)
    rcases hxCost with hx | hx <;> rcases hyCost with hy | hy <;> rcases hbCost with hb' | hb' <;> omega
  have hp8' : bareDegree G p = 8 := by
    rcases hxCost with hx | hx <;> rcases hyCost with hy | hy <;> omega
  have hpC : spokes G H p = 5 ∨ spokes G H p = 6 := by
    rcases hxCost with hx | hx <;> rcases hyCost with hy | hy <;> omega
  exact ⟨a,b,hab,ha,hb,haP,hbP,hA9,hB9,hp8',hpC⟩

open Classical in
private theorem nonbare_link_partner {M : Finset (Fin 67)} (hM : 4 ≤ M.card)
    (hTri : G.CliqueFreeOn (M : Set (Fin 67)) 3)
    (hSmall : ∀ T ⊆ M, G.IsIndepSet T → T.card ≤ 2) {x : Fin 67} (hx : x ∈ M) :
    ∃ y ∈ M.erase x, ¬ G.Adj x y := by
  by_contra! hAll
  have hInd : G.IsIndepSet (M.erase x : Finset (Fin 67)) := by
    intro a ha b hb hab he
    have hAB : G.IsClique (↑({a,b} : Finset (Fin 67)) : Set (Fin 67)) := by
      simpa using isClique_pair.mpr (fun _ => he)
    have hInsert : G.IsClique (insert x (↑({a,b} : Finset (Fin 67)) : Set (Fin 67))) := by
      rw [isClique_insert]
      refine ⟨hAB, ?_⟩
      intro w hw hxw
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with hwa | hwb
      · rw [hwa]; exact hAll a ha
      · rw [hwb]; exact hAll b hb
    have hCl : G.IsClique (↑({x,a,b} : Finset (Fin 67)) : Set (Fin 67)) := by
      simpa using hInsert
    exact hTri (coe_subset.mpr (insert_subset hx
      (insert_subset (mem_of_mem_erase ha) (singleton_subset_iff.mpr (mem_of_mem_erase hb)))))
      ⟨hCl, by simp [(ne_of_mem_erase ha).symm, (ne_of_mem_erase hb).symm, hab]⟩
  have hContr := hSmall (M.erase x) (erase_subset _ _) hInd
  rw [card_erase_of_mem hx] at hContr
  omega

open Classical in
theorem SevenContext.nonpure_cone_pair_impossible_of_degree_thirteen (c : SevenContext G H)
    {v p a x y : Fin 67} (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hCone : ConeGeometry G H v p) (hp13 : G.degree p = 13)
    (ha : a ∈ bareRow G v) (hap : a ≠ p) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : OrdinaryPrivateAt G (bareRow G v) a x) (hy : OrdinaryPrivateAt G (bareRow G v) a y)
    (hxy : x ≠ y) (hxP : x ∉ pureHighs G H) (hyP : y ∉ pureHighs G H) : G.Adj x y := by
  by_contra hMiss
  obtain ⟨_, _, hPCap, _, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have hp8 := c.grade_eight_seven_mate_grade_le_eight hv hv8 hv7 hCone
  have hx9 : bareDegree G x ≤ 9 := by
    have hTop := c.highGrade x hxH
    have hNot : bareDegree G x ≠ 10 := fun he => hxP (mem_filter.mpr ⟨hxH, c.grade_ten_pure_of_pure_cap hPCap hxH he⟩)
    omega
  have hy9 : bareDegree G y ≤ 9 := by
    have hTop := c.highGrade y hyH
    have hNot : bareDegree G y ≠ 10 := fun he => hyP (mem_filter.mpr ⟨hyH, c.grade_ten_pure_of_pure_cap hPCap hyH he⟩)
    omega
  obtain ⟨I, ⟨hI⟩⟩ := c.cone_low_pair_successor hv hv8 hv7 hCone hp8 hPCap ha hap hxH hyH hx hy hxy hMiss hx9 hy9
  have hpA : p ∈ bareRow G v := hCone.row.symm ▸ mem_insert_self _ _
  have hpx : p ≠ x := fun h => hx.1 (h ▸ hpA)
  have hpy : p ≠ y := fun h => hy.1 (h ▸ hpA)
  obtain ⟨a', b', hAB, hA, hB, hAP, hBP, _, _, hp8', hpC⟩ :=
    c.two_nonpure_cone_pair_partners hv hv8 hv7 hCone hp8 hpx hpy hxy hxP hyP hI
  let B := bareRow G p
  let M := nonbareOrdinary G p
  have hBHc : (B ∩ H).card = (bareRow G p ∩ H).card := rfl
  have hBcard : B.card = (bareRow G p).card := rfl
  have hBcon : bareContacts G (B \ H) p = bareContacts G (bareRow G p \ H) p := rfl
  have hp := hCone.mate_mem
  have hB8 : B.card = 8 := hp8'
  have hM5 : M.card = 5 := by
    have hM := nonbare_ord_card (G := G) p
    change M.card + bareDegree G p = G.degree p at hM
    omega
  have hpB : p ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hpM : p ∉ M := fun h => G.irrefl ((G.mem_neighborFinset p p).1 (mem_filter.mp h).1)
  have hTri := nonbare_ord_no_triangle c.fourFree p
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (B \ H) p at hKeep
  have hSmall (T : Finset (Fin 67)) (hTM : T ⊆ M) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hBRc : (B ∪ R).card = (bareRow G p ∪ R).card := rfl
    have hBRk : bareContacts G ((B ∪ R) \ H) p = bareContacts G ((bareRow G p ∪ R) \ H) p := rfl
    obtain ⟨hJ, hDis⟩ := bare_row_union_nonbare_independent (hT.mono (coe_subset.mpr hRT)) (hRT.trans hTM)
    have hJ11 : (B ∪ R).card = 11 := by rw [card_union_of_disjoint hDis, hB8, hR3]
    have hMono : bareContacts G (B \ H) p ≤ bareContacts G ((B ∪ R) \ H) p :=
      card_le_card (filter_subset_filter _ (sdiff_subset_sdiff_left _ subset_union_left))
    exact c.no_eleven_retaining_five hp hJ hJ11 (by omega)
  have hNoPair (T : Finset (Fin 67)) (hTM : T ⊆ M) (hT : G.IsIndepSet T) (hT2 : T.card = 2)
      (hCase : spokes G H p = 6 ∨ (T ∩ H).card ≤ 1) : False := by
    let J := B ∪ T
    have hJsumR : (∑ v ∈ J, bareDegree G v) = ∑ v ∈ bareRow G p ∪ T, bareDegree G v := rfl
    have hJeffR : effective G J = effective G (bareRow G p ∪ T) := rfl
    have hJconR : bareContacts G J p = bareContacts G (bareRow G p ∪ T) p := rfl
    have hJHcR : (J ∩ H).card = ((bareRow G p ∪ T) ∩ H).card := rfl
    have hJsdiffR : (J \ H).card = ((bareRow G p ∪ T) \ H).card := rfl
    have hJc : J.card = (B ∪ T).card := rfl
    have hJk : bareContacts G (J \ H) p = bareContacts G ((B ∪ T) \ H) p := rfl
    have hJTk : bareContacts G ((B ∪ T) \ H) p = bareContacts G ((bareRow G p ∪ T) \ H) p := rfl
    have hJHc : (J ∩ H).card = ((bareRow G p ∪ T) ∩ H).card := rfl
    obtain ⟨hJ, hDis⟩ := bare_row_union_nonbare_independent hT hTM
    have hJ10 : J.card = 10 := by
      change (B ∪ T).card = 10
      rw [card_union_of_disjoint hDis, hB8, hT2]
    have hpJ : p ∉ J := fun h => (mem_union.mp h).elim hpB (fun hm => hpM (hTM hm))
    have hKeepJ : bareContacts G (B \ H) p ≤ bareContacts G (J \ H) p :=
      card_le_card (filter_subset_filter _ (sdiff_subset_sdiff_left _ subset_union_left))
    rcases hCase with hp6 | hWidthT
    · exact c.no_ten_retaining_six hp hJ hJ10 (by omega)
    have hp5 : spokes G H p = 5 := by
      rcases hpC with hp5 | hp6
      · exact hp5
      · exact (c.no_ten_retaining_six hp hJ hJ10 (by omega)).elim
    have hWidth : (J ∩ H).card ≤ 4 := by
      have hCut := (bare_row_cut (G := G) (H := H) p).1
      change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
      have hB3 : (B ∩ H).card = 3 := by omega
      have hPart : J ∩ H = (B ∩ H) ∪ (T ∩ H) := union_inter_distrib_right B T H
      rw [hPart]
      have hUn := card_union_le (B ∩ H) (T ∩ H)
      omega
    have hLocal : OrdinaryLocal G J := by
      by_contra hNot
      obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
      have hK11 : K.card = 11 := by
        have hSize := hStep.size
        rw [hJ10] at hSize
        omega
      have hWidthK := step_high_bound (H := H) hStep
      have hKeepK := low_bare_contacts_after_enlargement (H := H) p hStep
      have hMono : bareContacts G (K \ H) p ≤ bareContacts G K p :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      obtain ⟨hMark, hRaw⟩ := c.eleven_retained_budget hp hK hK11 (by omega)
      omega
    have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
    have hCenter := centered_excess hJ hpJ
    have hOld : B ⊆ J.filter (Bare G p) := fun w hw =>
      mem_filter.mpr ⟨mem_union_left _ hw, (mem_filter.mp hw).2⟩
    have hTotal := card_le_card hOld
    change B.card ≤ bareContacts G J p at hTotal
    have hvJ : v ∈ J ∩ H := by
      have he := hCone.mate_bare
      exact mem_inter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
        ⟨he.1.symm, fun ⟨u,hup,huv⟩ => he.2 ⟨u,huv,hup⟩⟩⟩), hv⟩
    have hSum := sum_le_sum (s := (J ∩ H).erase v) (fun w hw => c.highGrade w (mem_inter.mp (mem_of_mem_erase hw)).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hvJ] at hSum
    have hPart := sum_erase_add (J ∩ H) (bareDegree G) hvJ
    have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound J
    have hCut := card_sdiff_add_card_inter J H
    have hLower : 69 ≤ ∑ v ∈ J, bareDegree G v := by
      have h1 := hCenter
      have h2 := hFloor
      have h3 : 8 ≤ bareContacts G J p := by omega
      omega
    have hUpper : ∑ v ∈ J, bareDegree G v ≤ 68 := by
      have h1 := hRaw
      have h2 := hSum
      have h3 := hPart
      have h4 : (J \ H).card + (J ∩ H).card = 10 := by
        have h5 := hCut
        omega
      have h5 := hWidth
      have h6 : bareDegree G v = 8 := hv8
      have h7 : 1 ≤ (J ∩ H).card := card_pos.mpr ⟨v, hvJ⟩
      omega
    omega
  have hMHigh : M ⊆ H := by
    intro w hw
    by_contra hwL
    obtain ⟨z, hz, hNot⟩ := nonbare_link_partner (by omega : 4 ≤ M.card) hTri hSmall hw
    let T : Finset (Fin 67) := {w,z}
    have hTM : T ⊆ M := insert_subset hw (singleton_subset_iff.mpr (mem_of_mem_erase hz))
    have hT2 : T.card = 2 := by simp [T, (ne_of_mem_erase hz).symm]
    have hT : G.IsIndepSet T := indep_insert_of_misses (by simp) (fun _ ht => (mem_singleton.mp ht).symm ▸ hNot)
    have hWidth : (T ∩ H).card ≤ 1 := by
      have hSub : T ∩ H ⊆ {z} := fun t ht =>
        (mem_insert.mp (mem_inter.mp ht).1).elim (fun he => (hwL (he ▸ (mem_inter.mp ht).2)).elim) id
      simpa using card_le_card hSub
    exact hNoPair T hTM hT hT2 (Or.inr hWidth)
  have hp5 : spokes G H p = 5 := by
    rcases hpC with h5 | h6
    · exact h5
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < M.card by omega)
    obtain ⟨z, hz, hNot⟩ := nonbare_link_partner (by omega : 4 ≤ M.card) hTri hSmall hw
    let T : Finset (Fin 67) := {w,z}
    exact (hNoPair T (insert_subset hw (singleton_subset_iff.mpr (mem_of_mem_erase hz)))
      (indep_insert_of_misses (by simp) (fun _ ht => (mem_singleton.mp ht).symm ▸ hNot))
      (by simp [T, (ne_of_mem_erase hz).symm]) (Or.inl h6)).elim
  let S := H.filter (G.Adj p)
  have hS8 : 8 ≤ S.card := by
    have hB3 : (B ∩ H).card = 3 := by
      have hCut := (bare_row_cut (G := G) (H := H) p).1
      change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
      omega
    have hDis : Disjoint (B ∩ H) M := disjoint_left.mpr fun w hw hm =>
      (mem_filter.mp hm).2 ((mem_filter.mp (mem_inter.mp hw).1).2)
    have hSub : (B ∩ H) ∪ M ⊆ S := by
      intro w hw
      rcases mem_union.mp hw with h | h
      · exact mem_filter.mpr ⟨(mem_inter.mp h).2, (mem_filter.mp (mem_inter.mp h).1).2.1⟩
      · exact mem_filter.mpr ⟨hMHigh h, (G.mem_neighborFinset p w).1 (mem_filter.mp h).1⟩
    have h := card_le_card hSub
    rw [card_union_of_disjoint hDis, hB3, hM5] at h
    exact h
  have hSub : S ⊆ H.erase p := fun w hw => mem_erase.mpr ⟨fun he => G.irrefl (he ▸ (mem_filter.mp hw).2), (mem_filter.mp hw).1⟩
  have hPart := card_sdiff_add_card_eq_card hSub
  rw [card_erase_of_mem hp, c.twelve] at hPart
  have hpI : p ∈ I ∩ H := hI.held (mem_insert_self _ _)
  have hIIn : (I ∩ H).erase p ⊆ (H.erase p) \ S := by
    intro w hw
    obtain ⟨hNe, hwIH⟩ := mem_erase.mp hw
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hwIH
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hNe, hwH⟩, fun h =>
      hI.indep (mem_inter.mp hpI).1 hwI hNe.symm (mem_filter.mp h).2⟩
  have hSize := card_le_card hIIn
  rw [card_erase_of_mem hpI, hI.width] at hSize
  omega

#print axioms SevenContext.two_nonpure_cone_pair_partners
#print axioms SevenContext.nonpure_cone_pair_impossible_of_degree_thirteen

end Erdos151.Order67.TwelveHighEleven
