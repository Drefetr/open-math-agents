import Order67PEmptyEightZeroPairK6Shape
import Order67PEmptyEightTerminals

/-! Extract the second six-hub terminal forced by a double-leaf parent. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_k6_parent_terminal_selects_four_leaves
    {G : SimpleGraph (Fin 67)} {H J L : Finset (Fin 67)}
    {d a e x A : Fin 67}
    (hU : H.filter (fun z => spokes G H z = 8) = {d, a, e, x} ∪ L)
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdNeA : d ≠ a) (hdNeE : d ≠ e) (hdNeX : d ≠ x)
    (haNeE : a ≠ e) (haNeX : a ≠ x) (heNeX : e ≠ x)
    (hLavoid : ∀ y ∈ L, y ≠ d ∧ y ≠ a ∧ y ≠ e ∧ y ≠ x)
    (hA : A ∈ J) (hxOmit : x ∉ J) (haOmit : a ∉ J)
    (hK6 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 6) :
    L ⊆ J := by
  let U := H.filter fun z => spokes G H z = 8
  have hdU : d ∈ U := by simp [U, hU]
  have haU : a ∈ U := by simp [U, hU]
  have heU : e ∈ U := by simp [U, hU]
  have hxU : x ∈ U := by simp [U, hU]
  have hPair : ({x, a} : Finset (Fin 67)) ⊆ U \ J := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_sdiff.mpr ⟨hxU, hxOmit⟩
    · exact mem_sdiff.mpr ⟨haU, haOmit⟩
  have hPairCard : ({x, a} : Finset (Fin 67)).card = 2 := by
    simp [Ne.symm haNeX]
  have hOmitCard : (U \ J).card = 2 := by
    have h := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at h
    change (U \ J).card + (J ∩ U).card = U.card at h
    change U.card = 8 at hUcard
    change (J ∩ U).card = 6 at hK6
    rw [hUcard, hK6] at h
    omega
  have hOmitEq : U \ J = {x, a} := by
    symm
    exact eq_of_subset_of_card_le hPair (by rw [hPairCard, hOmitCard])
  intro y hyL
  have hyU : y ∈ U := by
    change y ∈ H.filter (fun z => spokes G H z = 8)
    rw [hU]
    exact mem_union.mpr (Or.inr hyL)
  have hyNotPair : y ∉ ({x, a} : Finset (Fin 67)) := by
    simp only [mem_insert, mem_singleton]
    push_neg
    exact ⟨(hLavoid y hyL).2.2.2, (hLavoid y hyL).2.1⟩
  by_contra hyJ
  have hyOmit : y ∈ U \ J := mem_sdiff.mpr ⟨hyU, hyJ⟩
  rw [hOmitEq] at hyOmit
  exact hyNotPair hyOmit

#print axioms zero_pair_k6_parent_terminal_selects_four_leaves

open Classical in
theorem zero_pair_nonbare_k6_two_root_contradiction
    {G : SimpleGraph (Fin 67)} {H Jd Jx L : Finset (Fin 67)}
    {d a e x A : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hU : H.filter (fun z => spokes G H z = 8) = {d, a, e, x} ∪ L)
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdNeA : d ≠ a) (hdNeE : d ≠ e) (hdNeX : d ≠ x)
    (haNeE : a ≠ e) (haNeX : a ≠ x) (heNeX : e ≠ x)
    (hLavoid : ∀ y ∈ L, y ≠ d ∧ y ≠ a ∧ y ≠ e ∧ y ≠ x)
    (hShape : bareRemainingExcess G H Jd d = 0 ∧ e ∈ Jd ∧ x ∈ Jd ∧ L ⊆ Jd)
    (hdH : d ∈ H) (hdOmit : d ∉ Jd) (hJd : G.IsIndepSet Jd)
    (hAx : Bare G A x) (hAoutside : A ∉ H.filter (fun z => spokes G H z = 8))
    (hAH : A ∈ H)
    (hK6x : (Jx ∩ H.filter (fun z => spokes G H z = 8)).card = 6)
    (hJx : G.IsIndepSet Jx) (hSelectedX : bareContacts G (Jx \ H) x = 5)
    (hParentJx : A ∈ Jx) (hXomit : x ∉ Jx) (haOmit : a ∉ Jx)
    (hxH : x ∈ H) (hx8 : spokes G H x = 8)
    : False := by
  have hLJx : L ⊆ Jx := zero_pair_k6_parent_terminal_selects_four_leaves
    hU hUcard hdNeA hdNeE hdNeX haNeE haNeX heNeX hLavoid
    hParentJx hXomit haOmit hK6x
  have hpBare : Bare G x A := by
    rcases hAx with ⟨hAdj, hCommon⟩
    exact ⟨hAdj.symm, by
      rintro ⟨w, hwA, hwx⟩
      exact hCommon ⟨w, hwx, hwA⟩⟩
  have hLcard : L.card = 4 := by
    have hCoreDisj : Disjoint ({d, a, e, x} : Finset (Fin 67)) L := by
      refine disjoint_left.mpr ?_
      intro y hyCore hyL
      simp only [mem_insert, mem_singleton] at hyCore
      rcases hyCore with h | h | h | h
      · subst y; exact (hLavoid d hyL).1 rfl
      · subst y; exact (hLavoid a hyL).2.1 rfl
      · subst y; exact (hLavoid e hyL).2.2.1 rfl
      · subst y; exact (hLavoid x hyL).2.2.2 rfl
    have hCoreCard : ({d, a, e, x} : Finset (Fin 67)).card = 4 := by
      simp [hdNeA, hdNeE, hdNeX, haNeE, haNeX, heNeX]
    rw [hU, card_union_of_disjoint hCoreDisj, hCoreCard] at hUcard
    omega
  exact zero_pair_k6_two_terminal_four_leaf_contradiction
    hG hNo14 hH hLow hSpokes hAlpha hP hShape.1 hdH hdOmit hJd hShape.2.2.1
    hShape.2.2.2 hxH hx8 hLcard (by
        intro hxL
        have : x ∈ L := hxL
        exact (hLavoid x hxL).2.2.2 rfl)
    hJx hLJx hSelectedX hAH hpBare (by
      intro z hz
      have hzU : z ∈ H.filter (fun w => spokes G H w = 8) := by
        rw [hU]
        exact mem_union.mpr (Or.inr hz)
      have hzH := (mem_filter.mp hzU).1
      have hz8 := (mem_filter.mp hzU).2
      have hzNeX : z ≠ x := (hLavoid z hz).2.2.2
      have hAZ : A ≠ z := by
        intro heq
        subst z
        exact hAoutside hzU
      have hNoAdj : ¬ G.Adj z A := by
        intro hAdj
        exact hJx (hLJx hz) hParentJx hAZ.symm hAdj
      exact ⟨hzH, hz8, hzNeX, hAZ, hNoAdj⟩)

#print axioms zero_pair_nonbare_k6_two_root_contradiction

open Classical in
theorem zero_pair_parent_missed_high_terminal_has_six_hubs
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    {x a A : Fin 67}
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hxH : x ∈ H) (hx8 : spokes G H x = 8)
    (haH : a ∈ H) (ha8 : spokes G H a = 8)
    (hAx : Bare G A x) (hAa : Bare G A a)
    (hxa : x ≠ a)
    (hAH : A ∈ H)
    (hAoutside : A ∉ H.filter (fun z => spokes G H z = 8))
    (hTerminal : G.IsIndepSet J ∧ OrdinaryLocal G J ∧ A ∈ J ∧ x ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) x = 5 ∧
      (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J x +
        (∑ y ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun z => spokes G H z = 8)).card)
    (hK5Excluded : (J ∩ H.filter (fun z => spokes G H z = 8)).card ≠ 5) :
    (J ∩ H.filter (fun z => spokes G H z = 8)).card = 6 := by
  let U := H.filter fun z => spokes G H z = 8
  have hxU : x ∈ U := mem_filter.mpr ⟨hxH, hx8⟩
  have haU : a ∈ U := mem_filter.mpr ⟨haH, ha8⟩
  rcases hTerminal with ⟨hJ, hLocal, hAJ, hxOmit, hJcard, hS7, hSelected, hSlack⟩
  have haOmit : a ∉ J := by
    intro haJ
    have hAneA : A ≠ a := by
      intro heq
      subst A
      exact hAoutside (mem_filter.mpr ⟨haH, ha8⟩)
    exact hJ hAJ haJ hAneA hAa.1
  have hTwo : ({x, a} : Finset (Fin 67)) ⊆ U \ J := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_sdiff.mpr ⟨hxU, hxOmit⟩
    · exact mem_sdiff.mpr ⟨haU, haOmit⟩
  have hOmit : (U \ J).card ≥ 2 := by
    have hle := card_le_card hTwo
    simpa [hxa] using hle
  have hkUpper : (J ∩ U).card ≤ 6 := by
    have hc := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hc
    change (U \ J).card + (J ∩ U).card = U.card at hc
    change U.card = 8 at hUcard
    omega
  have hkLower : 5 ≤ (J ∩ U).card := by
    change 5 ≤ (J ∩ H.filter (fun z => spokes G H z = 8)).card
    have hs := hSlack
    omega
  have hkNe : (J ∩ U).card ≠ 5 := by
    change (J ∩ H.filter (fun z => spokes G H z = 8)).card ≠ 5 at hK5Excluded
    exact hK5Excluded
  change (J ∩ H.filter (fun z => spokes G H z = 8)).card = 6
  change (J ∩ H.filter (fun z => spokes G H z = 8)).card ≤ 6 at hkUpper
  change 5 ≤ (J ∩ H.filter (fun z => spokes G H z = 8)).card at hkLower
  change (J ∩ H.filter (fun z => spokes G H z = 8)).card ≠ 5 at hkNe
  omega

#print axioms zero_pair_parent_missed_high_terminal_has_six_hubs

open Classical in
theorem zero_pair_nonbare_single_centers_second_terminal_contradiction
    {G : SimpleGraph (Fin 67)} {H Jd L : Finset (Fin 67)}
    {d a e x A : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hU : H.filter (fun z => spokes G H z = 8) = {d, a, e, x} ∪ L)
    (hUcard : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hdNeA : d ≠ a) (hdNeE : d ≠ e) (hdNeX : d ≠ x)
    (haNeE : a ≠ e) (haNeX : a ≠ x) (heNeX : e ≠ x)
    (hLavoid : ∀ y ∈ L, y ≠ d ∧ y ≠ a ∧ y ≠ e ∧ y ≠ x)
    (hShape : bareRemainingExcess G H Jd d = 0 ∧ e ∈ Jd ∧ x ∈ Jd ∧ L ⊆ Jd)
    (hdH : d ∈ H) (hdOmit : d ∉ Jd) (hJd : G.IsIndepSet Jd)
    (hAx : Bare G A x) (hAa : Bare G A a) (hxa : x ≠ a)
    (hAH : A ∈ H) (hAoutside : A ∉ H.filter (fun z => spokes G H z = 8))
    (hK5Excluded : ∀ J : Finset (Fin 67),
      G.IsIndepSet J → OrdinaryLocal G J → A ∈ J → x ∉ J → J.card = 12 →
      (J ∩ H).card = 7 → bareContacts G (J \ H) x = 5 →
      (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J x +
        (∑ y ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) y -
            (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun z => spokes G H z = 8)).card →
      (J ∩ H.filter (fun z => spokes G H z = 8)).card ≠ 5) :
    False := by
  have hxH : x ∈ H := (mem_filter.mp (show x ∈ H.filter (fun z => spokes G H z = 8) from by
    rw [hU]
    simp [hdNeA, hdNeE, hdNeX, haNeE, haNeX, heNeX])).1
  have hx8 : spokes G H x = 8 := (mem_filter.mp (show x ∈ H.filter (fun z => spokes G H z = 8) from by
    rw [hU]
    simp [hdNeA, hdNeE, hdNeX, haNeE, haNeX, heNeX])).2
  have haH : a ∈ H := (mem_filter.mp (show a ∈ H.filter (fun z => spokes G H z = 8) from by
    rw [hU]
    simp [hdNeA, hdNeE, hdNeX, haNeE, haNeX, heNeX])).1
  have ha8 : spokes G H a = 8 := (mem_filter.mp (show a ∈ H.filter (fun z => spokes G H z = 8) from by
    rw [hU]
    simp [hdNeA, hdNeE, hdNeX, haNeE, haNeX, heNeX])).2
  have hMiss : ∀ y ∈ (lows H).filter (Bare G x), ¬ G.Adj A y := by
    intro y hy hAy
    have hxy : G.Adj x y := (mem_filter.mp hy).2.1
    exact hAx.2 ⟨y, hAy.symm, hxy.symm⟩
  obtain ⟨Jx, hJx, hLocalx, hAxJ, hxOmit, hJxCard, hSxCard, hSelectedX, hSlackX⟩ :=
    noP_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hUcard
      hxH hx8 hAH hMiss
  have hK5x := hK5Excluded Jx hJx hLocalx hAxJ hxOmit hJxCard hSxCard hSelectedX hSlackX
  have hK6x := zero_pair_parent_missed_high_terminal_has_six_hubs
    hUcard hxH hx8 haH ha8 hAx hAa hxa hAH hAoutside
    ⟨hJx, hLocalx, hAxJ, hxOmit, hJxCard, hSxCard, hSelectedX, hSlackX⟩ hK5x
  exact zero_pair_nonbare_k6_two_root_contradiction
    hG hNo14 hH hLow hSpokes hAlpha hP hU hUcard hdNeA hdNeE hdNeX
    haNeE haNeX heNeX hLavoid hShape hdH hdOmit hJd hAx hAoutside hAH
    hK6x hJx hSelectedX hAxJ hxOmit (by
      intro haJ
      have hAneA : A ≠ a := by
        intro heq
        subst A
        exact hAoutside (mem_filter.mpr ⟨haH, ha8⟩)
      exact hJx hAxJ haJ hAneA hAa.1)
    hxH hx8

#print axioms zero_pair_nonbare_single_centers_second_terminal_contradiction

end Erdos151.Order67.ThirteenHighThirteen
