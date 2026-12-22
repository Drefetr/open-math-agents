import Order67PEmptyEightZeroPairK6NonbareDE

/-! Construct the first d-root terminal and identify its omitted double leaf. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_nonbare_first_d_root_construct
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)}
    {D E d e : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hU : U = H.filter (fun z => spokes G H z = 8)) (hUcard : U.card = 8)
    (hNoPair : ∀ u ∈ H.filter (fun z => spokes G H z = 8),
      ∀ v ∈ H.filter (fun z => spokes G H z = 8), u ≠ v → ¬ Bare G u v)
    (hHubOne : ∀ u ∈ U, bareContacts G H u = 1)
    (hD : D ∈ H) (hDout : D ∉ U) (hd : d ∈ U) (hDd : Bare G D d)
    (hDfiber : U.filter (Bare G D) = {d})
    (hE : E ∈ H) (hEout : E ∉ U) (he : e ∈ U) (hEe : Bare G E e)
    (hDneE : D ≠ E)
    (hEfiber : U.filter (Bare G E) = {e})
    (hLeafEfiber : H.filter (Bare G e) = {E})
    (hDE : ¬ Bare G D E)
    (hOtherDouble : ∀ c ∈ H \ U, c ≠ D → c ≠ E → bareContacts G U c = 2) :
    ∃ J : Finset (Fin 67), ∃ a x A : Fin 67, ∃ L : Finset (Fin 67),
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ D ∈ J ∧ d ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧
      bareContacts G (J \ H) d = 5 ∧
      (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
        (∑ y ∈ (H \ J).erase d,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ U then 1 else 0))) + 10 ≤ 2 * (J ∩ U).card ∧
      U = {d, a, e, x} ∪ L ∧ d ≠ a ∧ d ≠ e ∧ d ≠ x ∧
      a ≠ e ∧ a ≠ x ∧ e ≠ x ∧
      (∀ y ∈ L, y ≠ d ∧ y ≠ a ∧ y ≠ e ∧ y ≠ x) ∧
      bareRemainingExcess G H J d = 0 ∧ e ∈ J ∧ x ∈ J ∧ L ⊆ J ∧
      A ∈ H ∧ A ∉ U ∧ A ∉ J ∧ Bare G A a ∧ Bare G A x ∧
      H.filter (Bare G a) = {A} := by
  have hCount : (H.filter (fun z => spokes G H z = 8)).card = 8 := by
    simpa [hU] using hUcard
  have bare_symm {u v : Fin 67} (hb : Bare G u v) : Bare G v u :=
    ⟨hb.1.symm, by rintro ⟨w, hwv, hwu⟩; exact hb.2 ⟨w, hwu, hwv⟩⟩
  have hdH : d ∈ H := by
    have := (mem_filter.mp (show d ∈ H.filter (fun z => spokes G H z = 8) from by
      simpa [hU] using hd)).1
    exact this
  have hd8 : spokes G H d = 8 := by
    have := (mem_filter.mp (show d ∈ H.filter (fun z => spokes G H z = 8) from by
      simpa [hU] using hd)).2
    exact this
  have hD8 : spokes G H D ≠ 8 := by
    intro hD8
    apply hDout
    rw [hU]
    exact mem_filter.mpr ⟨hD, hD8⟩
  have hDnoAdj : ∀ y ∈ (lows H).filter (Bare G d), ¬ G.Adj D y := by
    intro y hy hAdj
    have hdy : G.Adj d y := (mem_filter.mp hy).2.1
    exact hDd.2 ⟨y, hAdj.symm, hdy.symm⟩
  obtain ⟨J, hJ, hLocal, hDJ, hdOmit, hJcard, hJH, hSelected, hSlack⟩ :=
    noP_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hdH hd8 hD hDnoAdj
  have hGrade := noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hdH hd8 hD hD8 hDd.1.symm
  have hDdSymm : Bare G d D := by
    exact ⟨hDd.1.symm, by
      rintro ⟨w, hwd, hwD⟩
      exact hDd.2 ⟨w, hwD, hwd⟩⟩
  have hRaw : 88 ≤ ∑ y ∈ J, bareDegree G y := by
    have hFloor := effective_floor_at_local_twelve hG hNo14 hJ hLocal hJcard
    have hBound := cone_terminal_raw_ge_floor_add_retained hJ hdOmit
      (mem_inter.mpr ⟨hDJ, hD⟩) hDdSymm hFloor
    change 84 + (bareContacts G (J \ H) d - 1) ≤ ∑ y ∈ J, bareDegree G y at hBound
    rw [hSelected] at hBound
    omega
  have hDsel : D ∈ J ∩ H := mem_inter.mpr ⟨hDJ, hD⟩
  have hDoutU : D ∉ U := hDout
  have hJUNot5 : (J ∩ U).card ≠ 5 := by
    intro hk5
    by_cases hEJ : E ∈ J
    · exact zero_pair_k5_d_root_D_E_single_row_impossible hU hUcard hJ hdOmit hDsel
        hDoutU hDd hNoPair (by simpa [hU] using hk5) (by simpa [hU] using hSlack)
        hJH hDoutU (mem_inter.mpr ⟨hEJ, hE⟩) hEout hDneE hDfiber hEfiber
    · exact zero_pair_k5_d_root_any_companion_nonbare_DE_impossible
        hU hUcard hd hJ hJcard hJH hRaw hLow hSpokes hGrade.2 hdOmit hNoPair
        (by simpa [hU] using hk5) (by simpa [hU] using hSlack)
        hDsel hDoutU hDd hDfiber hE hEout hEJ hEfiber hDE hOtherDouble
  have hJU6 := zero_pair_d_terminal_selected_hub_count_eq_six
    (by simpa [hU] using (filter_subset _ _)) hJH hJUNot5 hDsel hDoutU (by
      simpa [hU] using hSlack)
  have hOutsideCard : ((J ∩ H) \ U).card = 1 := by
    have hEq : (J ∩ H) ∩ U = J ∩ U := by
      ext y
      simp only [mem_inter]
      constructor
      · rintro ⟨⟨hyJ, hyH⟩, hyU⟩
        exact ⟨hyJ, hyU⟩
      · rintro ⟨hyJ, hyU⟩
        have hyFilter : y ∈ H.filter (fun z => spokes G H z = 8) := by
          simpa [hU] using hyU
        exact ⟨⟨hyJ, (mem_filter.mp hyFilter).1⟩, hyU⟩
    have hs := card_sdiff_add_card_inter (J ∩ H) U
    rw [hEq, hJH, hJU6] at hs
    omega
  have hEomit : E ∉ J := by
    intro hEJ
    have hPair : ({D, E} : Finset (Fin 67)) ⊆ (J ∩ H) \ U := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_sdiff.mpr ⟨hDsel, hDout⟩
      · exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hEJ, hE⟩, hEout⟩
    have hPairCard : ({D, E} : Finset (Fin 67)).card = 2 := by simp [hDneE]
    have hle := card_le_card hPair
    rw [hPairCard, hOutsideCard] at hle
    omega
  have hRows := zero_pair_nonbare_DE_d_root_first_k6_rows
    (G := G) (H := H) (J := J) (U := U) (d := d) (D := D) (E := E) (e := e)
    hU hUcard (by simpa [hU] using (filter_subset _ _)) hd hJ hJcard hJH hRaw hLow hSpokes
    hGrade.2 hdOmit hNoPair hSlack hDsel hDoutU hDd hDfiber hE hEout hEomit
    hDneE.symm hEfiber hLeafEfiber hDE hOtherDouble
  have hk6 : (J ∩ U).card = 6 := by simpa [hU] using hRows.1
  have hOmitCard : (U \ J).card = 2 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change (U \ J).card + (J ∩ U).card = U.card at hs
    rw [hUcard, hk6] at hs
    omega
  have hdOmitU : d ∈ U \ J := mem_sdiff.mpr ⟨hd, hdOmit⟩
  have hNotSub : ¬ U \ J ⊆ {d} := by
    intro hsub
    have hle := card_le_card hsub
    rw [hOmitCard] at hle
    simp at hle
  obtain ⟨a, haOmit, haNotD⟩ := Finset.not_subset.mp hNotSub
  have haU : a ∈ U := (mem_sdiff.mp haOmit).1
  have haJ : a ∉ J := (mem_sdiff.mp haOmit).2
  have hda : d ≠ a := by
    intro heq
    exact haNotD (by simpa [heq] using (show d ∈ ({d} : Finset (Fin 67)) from by simp))
  have hOmitEq : U \ J = {d, a} :=
    zero_pair_k6_named_omitted_pair_exact hU hUcard hk6 hd haU hdOmit haJ hda
  have hEneDHub : d ≠ e := by
    intro heq
    subst e
    have hDIn : D ∈ H.filter (Bare G d) := mem_filter.mpr ⟨hD, hDdSymm⟩
    rw [hLeafEfiber] at hDIn
    exact hDneE (mem_singleton.mp hDIn)
  have hdFilter : d ∈ H.filter (fun z => spokes G H z = 8) := by simpa [hU] using hd
  have heFilter : e ∈ H.filter (fun z => spokes G H z = 8) := by simpa [hU] using he
  have hEsel : e ∈ J := zero_pair_k6_first_d_forces_e_selected
    hDsel (by simpa [hU] using hDoutU) hdFilter heFilter hCount hdOmit hEneDHub
    hE (by simpa [hU] using hEout) hEomit hDneE.symm hDE
    (by simpa [hU] using hEfiber) hLeafEfiber
    hJH (by simpa [hU] using hk6) (by simpa [hU] using hSlack)
  have haNeE : a ≠ e := by
    intro heq
    subst a
    exact haJ hEsel
  have haFilter : a ∈ H.filter (fun z => spokes G H z = 8) := by
    simpa [hU] using haU
  have hAExists : ∃ A ∈ H.filter (Bare G a), A ∉ U := by
    have hSub : (H.filter (Bare G a)).card = 1 := by
      have hOne := hHubOne a haU
      simpa [bareContacts] using hOne
    have hPos : 0 < (H.filter (Bare G a)).card := by rw [hSub]; omega
    obtain ⟨A, hAh⟩ := Finset.card_pos.mp hPos
    refine ⟨A, hAh, ?_⟩
    intro hAU
    have hAbare := (mem_filter.mp hAh).2
    have hAne : a ≠ A := by
      intro heq
      subst A
      exact G.irrefl hAbare.1
    exact hNoPair a (by simpa [hU] using haU) A (by simpa [hU] using hAU) hAne hAbare
  obtain ⟨A, hAfilter, hAout⟩ := hAExists
  have hAa : Bare G A a := bare_symm (mem_filter.mp hAfilter).2
  have hAH : A ∈ H := (mem_filter.mp hAfilter).1
  have hAneD : A ≠ D := by
    intro heq
    subst A
    have haD : a ∈ U.filter (Bare G D) := mem_filter.mpr ⟨haU, hAa⟩
    rw [hDfiber] at haD
    exact hda (mem_singleton.mp haD).symm
  have hAneE : A ≠ E := by
    intro heq
    subst A
    have haE : a ∈ U.filter (Bare G E) := mem_filter.mpr ⟨haU, hAa⟩
    rw [hEfiber] at haE
    exact haNeE (mem_singleton.mp haE)
  have hAcontacts : bareContacts G U A = 2 :=
    hOtherDouble A (mem_sdiff.mpr ⟨hAH, hAout⟩) hAneD hAneE
  have hAFiberCard : (U.filter (Bare G A)).card = 2 := by
    simpa [bareContacts] using hAcontacts
  have haInAFiber : a ∈ U.filter (Bare G A) := mem_filter.mpr ⟨haU, hAa⟩
  have hAFiberNotSub : ¬ U.filter (Bare G A) ⊆ {a} := by
    intro hsub
    have hle := card_le_card hsub
    rw [hAFiberCard] at hle
    simp at hle
  obtain ⟨x, hxA, hxNotA⟩ := Finset.not_subset.mp hAFiberNotSub
  have hxU : x ∈ U := (mem_filter.mp hxA).1
  have hAx : Bare G A x := (mem_filter.mp hxA).2
  have hax : a ≠ x := by
    intro heq
    exact hxNotA (by simpa [heq] using hxA)
  have hDhighFiber : H.filter (Bare G d) = {D} := by
    have hCard : (H.filter (Bare G d)).card = 1 := by
      simpa [bareContacts] using hHubOne d hd
    have hDmem : D ∈ H.filter (Bare G d) := mem_filter.mpr ⟨hD, hDdSymm⟩
    apply subset_antisymm
    · intro y hy
      by_contra hyD
      have hPair : ({D, y} : Finset (Fin 67)) ⊆ H.filter (Bare G d) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hDmem
        · exact hy
      have hPairCard : ({D, y} : Finset (Fin 67)).card = 2 := by
        have hyNe : y ≠ D := by simpa using hyD
        simp [hyNe.symm]
      have hle := card_le_card hPair
      rw [hPairCard, hCard] at hle
      omega
    · intro y hy
      simp only [mem_singleton] at hy
      subst y
      exact hDmem
  have hdNeX : d ≠ x := by
    intro heq
    subst x
    have hAin : A ∈ H.filter (Bare G d) := mem_filter.mpr ⟨hAH, bare_symm hAx⟩
    rw [hDhighFiber] at hAin
    exact hAneD (mem_singleton.mp hAin)
  have hxSelected : x ∈ J := by
    by_contra hxNotJ
    have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨hxU, hxNotJ⟩
    rw [hOmitEq] at hxO
    have hxEq : x = d ∨ x = a := by
      simpa only [mem_insert, mem_singleton] using hxO
    rcases hxEq with hxD | hxA
    · exact hdNeX hxD.symm
    · exact hax hxA.symm
  have hAomit : A ∉ J := by
    intro hAJ
    have hAneX : A ≠ x := by
      intro heq
      subst x
      exact G.irrefl hAx.1
    exact hJ hAJ hxSelected hAneX hAx.1
  have hLeafAfiber : H.filter (Bare G a) = {A} := by
    have hCard : (H.filter (Bare G a)).card = 1 := by
      simpa [bareContacts] using hHubOne a haU
    have hSub : H.filter (Bare G a) ⊆ {A} := by
      intro y hy
      by_contra hyA
      have hPair : ({A, y} : Finset (Fin 67)) ⊆ H.filter (Bare G a) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hAfilter
        · exact hy
      have hPairCard : ({A, y} : Finset (Fin 67)).card = 2 := by
        have hyNe : y ≠ A := by simpa using hyA
        simp [hyNe.symm]
      have hle := card_le_card hPair
      rw [hPairCard, hCard] at hle
      omega
    apply subset_antisymm hSub
    intro y hy
    simp only [mem_singleton] at hy
    subst y
    exact hAfilter
  let L := U \ {d, a, e, x}
  have hCoreSub : ({d, a, e, x} : Finset (Fin 67)) ⊆ U := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hd
    · exact haU
    · exact he
    · exact hxU
  have hUdecomp : U = {d, a, e, x} ∪ L := by
    ext y
    simp only [L, mem_union, mem_sdiff]
    constructor
    · intro hyU
      by_cases hyCore : y ∈ ({d, a, e, x} : Finset (Fin 67))
      · exact Or.inl hyCore
      · exact Or.inr ⟨hyU, hyCore⟩
    · rintro (hyCore | ⟨hyU, _⟩)
      · exact hCoreSub hyCore
      · exact hyU
  have hLavoid : ∀ y ∈ L, y ≠ d ∧ y ≠ a ∧ y ≠ e ∧ y ≠ x := by
    intro y hy
    have hyCore : y ∉ ({d, a, e, x} : Finset (Fin 67)) := (mem_sdiff.mp hy).2
    simp only [mem_insert, mem_singleton, not_or, not_and] at hyCore
    exact hyCore
  have heNeX : e ≠ x := by
    intro heq
    subst x
    have hAIn : A ∈ H.filter (Bare G e) := mem_filter.mpr ⟨hAH, bare_symm hAx⟩
    rw [hLeafEfiber] at hAIn
    exact hAneE (mem_singleton.mp hAIn)
  have hExact := zero_pair_nonbare_DE_d_root_exact_terminal_shape
    (G := G) (H := H) (J := J) (U := U) (L := L) (d := d) (a := a) (e := e) (x := x)
    (D := D) (A := A) (E := E)
    hU hUcard (by rw [hU]; exact filter_subset _ _) hd
    hJ hJcard hJH hRaw hLow hSpokes hGrade.2 hdOmit hNoPair hSlack
    hDsel hDoutU hDd hDfiber hE hEout hEomit hDneE.symm hEfiber hLeafEfiber hDE
    hOtherDouble (by simpa [hU] using hUdecomp)
    hda hEneDHub hdNeX haNeE hax heNeX hLavoid haJ hAH hAomit hLeafAfiber
  have hShape : bareRemainingExcess G H J d = 0 ∧ e ∈ J ∧ x ∈ J ∧ L ⊆ J := by
    simpa [L] using hExact
  have hSlackU : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
      2 * (J ∩ U).card := by simpa [hU] using hSlack
  exact ⟨J, a, x, A, L, hJ, hLocal, hDJ, hdOmit, hJcard, hJH, hSelected, hSlackU,
    hUdecomp, hda, hEneDHub, hdNeX, haNeE, hax, heNeX, hLavoid, hShape.1,
    hShape.2.1, hShape.2.2.1, hShape.2.2.2, hAH, hAout, hAomit, hAa, hAx,
    hLeafAfiber⟩

#print axioms zero_pair_nonbare_first_d_root_construct
end Erdos151.Order67.ThirteenHighThirteen
