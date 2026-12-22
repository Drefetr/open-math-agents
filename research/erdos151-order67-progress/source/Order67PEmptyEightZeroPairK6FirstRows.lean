import Order67PEmptyEightZeroPairK6Shape

/-! Exact center count and the E/e rows for the first d terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Classical
open ElevenHighThirteen (spokes)

theorem zero_pair_k6_first_d_center_and_E_rows
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    {D E e : Fin 67}
    (hU : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8) (hUsub : U ⊆ H)
    (hJH : (J ∩ H).card = 7) (hJU : (J ∩ U).card = 6)
    (hDsel : D ∈ J ∩ H) (hDout : D ∉ U)
    (hE : E ∈ H) (hEout : E ∉ U) (hEJ : E ∉ J) (hEneD : E ≠ D)
    (hDE : ¬ Bare G D E)
    (hEfiber : U.filter (Bare G E) = {e})
    (hLeafFiber : H.filter (Bare G e) = {E}) :
    (J ∩ H) \ U = {D} ∧
    (bareContacts G (J ∩ H) E = (if e ∈ J then 1 else 0)) ∧
    (e ∉ J → bareContacts G (J ∩ H) e = 0) := by
  have hIntersect : (J ∩ H) ∩ U = J ∩ U := by
    ext y
    simp only [mem_inter]
    constructor
    · rintro ⟨⟨hyJ, hyH⟩, hyU⟩
      exact ⟨hyJ, hyU⟩
    · rintro ⟨hyJ, hyU⟩
      exact ⟨⟨hyJ, hUsub hyU⟩, hyU⟩
  have hOutsideCard : ((J ∩ H) \ U).card = 1 := by
    have hs := card_sdiff_add_card_inter (J ∩ H) U
    rw [hIntersect, hJH, hJU] at hs
    omega
  have hDoutSelected : D ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨hDsel, hDout⟩
  have hDsingleton : (J ∩ H) \ U = {D} := by
    have hSub : {D} ⊆ (J ∩ H) \ U := by simpa using hDoutSelected
    have hRev : (J ∩ H) \ U ⊆ {D} := by
      intro y hy
      by_contra hyD
      have hTwo : insert y {D} ⊆ (J ∩ H) \ U := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hy
        · exact hSub (by simp)
      have hCard : (insert y {D} : Finset (Fin 67)).card = 2 := by simp [hyD]
      have hle := card_le_card hTwo
      rw [hCard, hOutsideCard] at hle
      omega
    exact subset_antisymm hRev hSub
  have hSymm {u v : Fin 67} (h : Bare G u v) : Bare G v u := by
    exact ⟨h.1.symm, by
      rintro ⟨w, hwv, hwu⟩
      exact h.2 ⟨w, hwu, hwv⟩⟩
  have hEFiberSubset : (J ∩ H).filter (Bare G E) ⊆ {e} := by
    intro y hy
    have hyS := (mem_filter.mp hy).1
    have hyBare := (mem_filter.mp hy).2
    by_cases hyU : y ∈ U
    · have hyEq : y = e := by
        have : y ∈ U.filter (Bare G E) := mem_filter.mpr ⟨hyU, hyBare⟩
        rw [hEfiber] at this
        simpa using this
      simpa [hyEq]
    · have hyD : y = D := by
        have hyOut : y ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨hyS, hyU⟩
        rw [hDsingleton] at hyOut
        simpa using hyOut
      subst y
      exact False.elim (hDE (hSymm hyBare))
  have hEFiberExact (heJ : e ∈ J) : (J ∩ H).filter (Bare G E) = {e} := by
    apply subset_antisymm hEFiberSubset
    intro y hy
    simp only [mem_singleton] at hy
    subst y
    have heU : e ∈ U := by
      have heF : e ∈ U.filter (Bare G E) := by rw [hEfiber]; simp
      exact (mem_filter.mp heF).1
    have heBare : Bare G E e := by
      have heF : e ∈ U.filter (Bare G E) := by rw [hEfiber]; simp
      exact (mem_filter.mp heF).2
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨heJ, hUsub heU⟩, heBare⟩
  have hEContacts : bareContacts G (J ∩ H) E = if e ∈ J then 1 else 0 := by
    unfold bareContacts
    by_cases heJ : e ∈ J
    · rw [hEFiberExact heJ]
      simp [heJ]
    · have hEmpty : (J ∩ H).filter (Bare G E) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have hyEq : y = e := by
          have := hEFiberSubset hy
          simpa using this
        subst y
        exact heJ ((mem_inter.mp (mem_filter.mp hy).1).1)
      rw [hEmpty]
      simp [heJ]
  have hLeafContacts (heJ : e ∉ J) : bareContacts G (J ∩ H) e = 0 := by
    unfold bareContacts
    have hEmpty : (J ∩ H).filter (Bare G e) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyH : y ∈ H := (mem_inter.mp (mem_filter.mp hy).1).2
      have hyBare := (mem_filter.mp hy).2
      have hyEq : y = E := by
        have : y ∈ H.filter (Bare G e) := mem_filter.mpr ⟨hyH, hyBare⟩
        rw [hLeafFiber] at this
        simpa using this
      subst y
      exact hEJ ((mem_inter.mp (mem_filter.mp hy).1).1)
    rw [hEmpty]
    simp
  exact ⟨hDsingleton, hEContacts, hLeafContacts⟩

#print axioms zero_pair_k6_first_d_center_and_E_rows

end Erdos151.Order67.ThirteenHighThirteen


namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Classical
open ElevenHighThirteen (spokes)

theorem zero_pair_k6_first_d_terminal_shape_from_named_profile
    {G : SimpleGraph (Fin 67)} {H J L : Finset (Fin 67)}
    {d a e x D E A : Fin 67}
    (hUdecomp : H.filter (fun z => spokes G H z = 8) = {d, a, e, x} ∪ L)
    (hdNeA : d ≠ a) (hdNeE : d ≠ e) (hdNeX : d ≠ x)
    (haNeE : a ≠ e) (haNeX : a ≠ x) (heNeX : e ≠ x)
    (hLavoid : ∀ y ∈ L, y ≠ d ∧ y ≠ a ∧ y ≠ e ∧ y ≠ x)
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdOmit : d ∉ J) (haOmit : a ∉ J)
    (hDsel : D ∈ J ∩ H) (hDout : D ∉ H.filter (fun z => spokes G H z = 8))
    (hE : E ∈ H) (hEout : E ∉ H.filter (fun z => spokes G H z = 8))
    (hEJ : E ∉ J) (hEneD : E ≠ D) (hDE : ¬ Bare G D E)
    (hEfiber : (H.filter (fun z => spokes G H z = 8)).filter (Bare G E) = {e})
    (hLeafEfiber : H.filter (Bare G e) = {E})
    (hA : A ∈ H) (hAJ : A ∉ J)
    (hLeafAfiber : H.filter (Bare G a) = {A})
    (hk6 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 6)
    (hS7 : (J ∩ H).card = 7)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun z => spokes G H z = 8)).card) :
    bareRemainingExcess G H J d = 0 ∧ e ∈ J ∧ x ∈ J ∧ L ⊆ J := by
  let U := H.filter fun z => spokes G H z = 8
  have hUsubset : U ⊆ H := by simp [U]
  have hRows := zero_pair_k6_first_d_center_and_E_rows
    (G := G) (H := H) (J := J) (U := U) (D := D) (E := E) (e := e)
    rfl (by simpa [U] using hUcard) hUsubset hS7 (by simpa [U] using hk6)
    hDsel (by simpa [U] using hDout) hE (by simpa [U] using hEout) hEJ hEneD hDE
    (by simpa [U] using hEfiber) hLeafEfiber
  have heCenterChosen : e ∈ J → bareContacts G (J ∩ H) E ≤ 1 := by
    intro heJ
    rw [hRows.2.1]
    simp [heJ]
  have heCenterMissed : e ∉ J → bareContacts G (J ∩ H) E = 0 := by
    intro heJ
    rw [hRows.2.1]
    simp [heJ]
  have heLeafMissed : e ∉ J → bareContacts G (J ∩ H) e = 0 := hRows.2.2
  have haLeaf : bareContacts G (J ∩ H) a = 0 := by
    unfold bareContacts
    have hEmpty : (J ∩ H).filter (Bare G a) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyJ : y ∈ J := (mem_inter.mp (mem_filter.mp hy).1).1
      have hyH : y ∈ H := (mem_inter.mp (mem_filter.mp hy).1).2
      have hyBare := (mem_filter.mp hy).2
      have hyEq : y = A := by
        have hf : y ∈ H.filter (Bare G a) := mem_filter.mpr ⟨hyH, hyBare⟩
        rw [hLeafAfiber] at hf
        simpa using hf
      subst y
      exact hAJ hyJ
    rw [hEmpty]
    simp
  exact zero_pair_k6_d_terminal_exact_shape hUdecomp hUcard
    hdNeA hdNeE hdNeX haNeE haNeX heNeX hLavoid hdOmit haOmit
    hE hEout hEJ heCenterChosen heCenterMissed heLeafMissed haLeaf hk6 hSlack


open Classical in
theorem zero_pair_k6_named_omitted_pair_exact
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)} {d a : Fin 67}
    (hUeq : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8) (hJU : (J ∩ U).card = 6)
    (hd : d ∈ U) (ha : a ∈ U) (hdOmit : d ∉ J) (haOmit : a ∉ J)
    (hNe : d ≠ a) : U \ J = {d, a} := by
  have hOmitCard : (U \ J).card = 2 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change (U \ J).card + (J ∩ U).card = U.card at hs
    rw [hJU, hUcard] at hs
    omega
  have hPair : ({d, a} : Finset (Fin 67)) ⊆ U \ J := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_sdiff.mpr ⟨hd, hdOmit⟩
    · exact mem_sdiff.mpr ⟨ha, haOmit⟩
  have hPairCard : ({d, a} : Finset (Fin 67)).card = 2 := by simp [hNe]
  have hReverse : U \ J ⊆ {d, a} := by
    intro y hy
    by_contra hyPair
    have hThree : insert y {d, a} ⊆ U \ J := by
      intro z hz
      simp only [mem_insert, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hy
      · exact hPair (by simp)
      · exact hPair (by simp)
    have hThreeCard : (insert y {d, a} : Finset (Fin 67)).card = 3 := by
      simp [hyPair, hNe]
    have hle := card_le_card hThree
    rw [hThreeCard, hOmitCard] at hle
    omega
  exact subset_antisymm hReverse hPair

#print axioms zero_pair_k6_named_omitted_pair_exact

open Classical in
theorem zero_pair_k6_first_d_forces_e_selected
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    {d e D E : Fin 67}
    (hDsel : D ∈ J ∩ H) (hDout : D ∉ H.filter (fun z => spokes G H z = 8))
    (hdU : d ∈ H.filter (fun z => spokes G H z = 8))
    (heU : e ∈ H.filter (fun z => spokes G H z = 8))
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdOmit : d ∉ J) (hde : d ≠ e) (heH : E ∈ H) (heOut : E ∉ H.filter (fun z => spokes G H z = 8))
    (heJ : E ∉ J) (hEneD : E ≠ D) (hDE : ¬ Bare G D E)
    (hEfiber : (H.filter (fun z => spokes G H z = 8)).filter (Bare G E) = {e})
    (hLeafFiber : H.filter (Bare G e) = {E})
    (hJH : (J ∩ H).card = 7)
    (hk6 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 6)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
      2 * (J ∩ H.filter (fun z => spokes G H z = 8)).card) : e ∈ J := by
  by_contra heOmit
  let U := H.filter fun z => spokes G H z = 8
  have hRows := zero_pair_k6_first_d_center_and_E_rows
    (G := G) (H := H) (J := J) (U := U) (D := D) (E := E) (e := e)
    rfl (by simpa [U] using hUcard) (by simp [U]) hJH (by simpa [U] using hk6)
    hDsel (by simpa [U] using hDout) heH (by simpa [U] using heOut) heJ hEneD hDE
    (by simpa [U] using hEfiber) hLeafFiber
  have hEzero : bareContacts G (J ∩ H) E = 0 := by
    rw [hRows.2.1]
    simp [heOmit]
  have heZero : bareContacts G (J ∩ H) e = 0 := hRows.2.2 heOmit
  let W := (H \ J).erase d
  let shortage (y : Fin 67) :=
    2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
  have hEne : E ≠ d := by
    intro h
    subst E
    exact heOut (by simpa [U] using hdU)
  have hed : e ≠ d := by
    intro h
    exact hde h.symm
  have hEW : E ∈ W := mem_erase.mpr ⟨hEne, mem_sdiff.mpr ⟨heH, heJ⟩⟩
  have hedW : e ∈ W := mem_erase.mpr ⟨hed, mem_sdiff.mpr ⟨(mem_filter.mp heU).1, heOmit⟩⟩
  have hEshort : shortage E = 2 := by
    have hEnotU : E ∉ U := by simpa [U] using heOut
    simp [shortage, hEzero, hEnotU]
  have heU' : e ∈ U := by simpa [U] using heU
  have heshort : shortage e = 1 := by simp [shortage, heZero, heU']
  have hPairSub : ({E, e} : Finset (Fin 67)) ⊆ W := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact hEW
    · exact hedW
  have hEne : E ≠ e := by
    intro h
    subst E
    exact heOut (by simpa [U] using heU)
  have hPairSum : shortage E + shortage e ≤ ∑ y ∈ W, shortage y := by
    have hsum := sum_le_sum_of_subset_of_nonneg (f := shortage) hPairSub
      (fun _ _ _ => Nat.zero_le _)
    simpa [hEne, add_comm, add_left_comm, add_assoc] using hsum
  have hSlack' := hSlack
  rw [hk6] at hSlack'
  have hUpper : (∑ y ∈ W, shortage y) ≤ 2 := by
    change (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ W, shortage y) + 10 ≤ 12 at hSlack'
    omega
  rw [hEshort, heshort] at hPairSum
  omega

#print axioms zero_pair_k6_first_d_forces_e_selected


open TwelveHighUpper (eightTenHighs)
open ElevenHighThirteen (lows)
open Classical in
theorem zero_pair_first_d_missed_terminal_exists
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {d D : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdH : d ∈ H) (hd8 : spokes G H d = 8)
    (hDH : D ∈ H) (hDd : Bare G D d) :
    let U := H.filter (fun z => spokes G H z = 8)
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      D ∈ J ∧ d ∉ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      bareContacts G (J \ H) d = 5 ∧
      (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
        (∑ y ∈ (H \ J).erase d,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
        2 * (J ∩ U).card := by
  have hMiss : ∀ y ∈ (lows H).filter (Bare G d), ¬ G.Adj D y := by
    intro y hy hDy
    have hdAdj : G.Adj d y := (mem_filter.mp hy).2.1
    exact hDd.2 ⟨y, hDy.symm, hdAdj.symm⟩
  obtain ⟨J, hJ, hLocal, hDJ, hdOmit, hCard, hS7, hSelected, hSlack⟩ :=
    noP_eight_missed_high_terminal (u := d) (v := D) hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hdH hd8 hDH hMiss
  exact ⟨J, hJ, hLocal, hDJ, hdOmit, hCard, hS7, hSelected, hSlack⟩

#print axioms zero_pair_first_d_missed_terminal_exists

end Erdos151.Order67.ThirteenHighThirteen
