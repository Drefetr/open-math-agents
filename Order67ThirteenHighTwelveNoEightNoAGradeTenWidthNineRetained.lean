import Order67ThirteenHighTwelveNoEightNoAGradeTenWidthNineProbe

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (bare_row_card)

open Classical in
theorem retained_p_high_sum_bound
    {G : SimpleGraph (Fin 67)} {H I J D : Finset (Fin 67)} {p : Fin 67}
    (hClass : ∀ x ∈ J ∩ H, x = p ∨ x ∈ D ∨ bareDegree G x = 7)
    (hp10 : bareDegree G p = 10) (hpS : p ∈ J ∩ H) (hpD : p ∉ D)
    (hDGrade : ∀ x ∈ J ∩ H, x ∈ D → bareDegree G x = 9)
    (hDCard : D.card = 2) :
    (∑ x ∈ J ∩ H, bareDegree G x) ≤ 7 * (J ∩ H).card + 7 := by
  let S := J ∩ H
  let SD := S.filter (fun x => x ∈ D)
  have hpSD : p ∉ SD := by
    intro h
    exact hpD (mem_filter.mp h).2
  have hPoint : ∀ x ∈ S,
      bareDegree G x ≤ 7 + 3 * (if x = p then 1 else 0) +
        2 * (if x ∈ D then 1 else 0) := by
    intro x hx
    rcases hClass x hx with rfl | hxD | hx7
    · simp [hp10]
    · have hxne : x ≠ p := by
        intro he
        subst x
        exact hpD hxD
      simp [hxne, hxD, hDGrade x hx hxD]
    · by_cases hxp : x = p
      · subst x
        omega
      · by_cases hxd : x ∈ D
        · have hx9 := hDGrade x hx hxd
          omega
        · simp [hxp, hxd, hx7]
  have hSum := sum_le_sum (s := S) hPoint
  have hPCount : (∑ x ∈ S, (if x = p then 1 else 0)) = 1 := by
    rw [← sum_filter]
    have hEq : S.filter (fun x => x = p) = {p} := by
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, hxp⟩
        exact hxp
      · intro hx
        subst x
        exact ⟨hpS, rfl⟩
    rw [hEq]
    simp
  have hDCount : (∑ x ∈ S, (if x ∈ D then 1 else 0)) = SD.card := by
    rw [← sum_filter]
    simp [SD]
  have hSumRepr :
      (∑ x ∈ S, (7 + 3 * (if x = p then 1 else 0) +
          2 * (if x ∈ D then 1 else 0))) =
        7 * S.card + 3 + 2 * SD.card := by
    calc
      _ = (∑ x ∈ S, 7) +
          (∑ x ∈ S, 3 * (if x = p then 1 else 0)) +
          (∑ x ∈ S, 2 * (if x ∈ D then 1 else 0)) := by
            simp only [sum_add_distrib, add_assoc]
      _ = 7 * S.card + 3 + 2 * SD.card := by
            have hConst : (∑ x ∈ S, (7 : ℕ)) = 7 * S.card := by
              simp [Nat.mul_comm]
            have hPWeighted :
                (∑ x ∈ S, 3 * (if x = p then 1 else 0)) = 3 := by
              rw [← Finset.mul_sum, hPCount]
              simp
            have hDWeighted :
                (∑ x ∈ S, 2 * (if x ∈ D then 1 else 0)) = 2 * SD.card := by
              rw [← Finset.mul_sum, hDCount]
            rw [hConst, hPWeighted, hDWeighted]
  have hSDCard : SD.card ≤ 2 := by
    have hSub : SD ⊆ D := fun _ hx => (mem_filter.mp hx).2
    exact (card_le_card hSub).trans_eq hDCard
  calc
    _ ≤ ∑ x ∈ S, (7 + 3 * (if x = p then 1 else 0) +
        2 * (if x ∈ D then 1 else 0)) := hSum
    _ = 7 * S.card + 3 + 2 * SD.card := hSumRepr
    _ ≤ 7 * S.card + 7 := by
      have hSDCard : SD.card ≤ 2 := by
        have hSub : SD ⊆ D := fun _ hx => (mem_filter.mp hx).2
        exact (card_le_card hSub).trans_eq hDCard
      omega
    _ = 7 * (J ∩ H).card + 7 := rfl

open Classical in
theorem retained_p_high_sum_bound_one_selected_D
    {G : SimpleGraph (Fin 67)} {H J D : Finset (Fin 67)} {p : Fin 67}
    (hClass : ∀ x ∈ J ∩ H, x = p ∨ x ∈ D ∨ bareDegree G x = 7)
    (hp10 : bareDegree G p = 10) (hpS : p ∈ J ∩ H) (hpD : p ∉ D)
    (hDGrade : ∀ x ∈ J ∩ H, x ∈ D → bareDegree G x = 9)
    (hDSelected : ((J ∩ H).filter (fun x => x ∈ D)).card ≤ 1) :
    (∑ x ∈ J ∩ H, bareDegree G x) ≤ 7 * (J ∩ H).card + 5 := by
  let S := J ∩ H
  let SD := S.filter (fun x => x ∈ D)
  have hpSD : p ∉ SD := by
    intro h
    exact hpD (mem_filter.mp h).2
  have hPoint : ∀ x ∈ S,
      bareDegree G x ≤ 7 + 3 * (if x = p then 1 else 0) +
        2 * (if x ∈ D then 1 else 0) := by
    intro x hx
    rcases hClass x hx with rfl | hxD | hx7
    · simp [hp10]
    · have hxne : x ≠ p := by
        intro he
        subst x
        exact hpD hxD
      simp [hxne, hxD, hDGrade x hx hxD]
    · by_cases hxp : x = p
      · subst x
        omega
      · by_cases hxd : x ∈ D
        · have hx9 := hDGrade x hx hxd
          omega
        · simp [hxp, hxd, hx7]
  have hSum := sum_le_sum (s := S) hPoint
  have hPCount : (∑ x ∈ S, (if x = p then 1 else 0)) = 1 := by
    rw [← sum_filter]
    have hEq : S.filter (fun x => x = p) = {p} := by
      ext x
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, hxp⟩
        exact hxp
      · intro hxp
        subst x
        exact ⟨hpS, rfl⟩
    rw [hEq]
    simp
  have hDCount : (∑ x ∈ S, (if x ∈ D then 1 else 0)) = SD.card := by
    rw [← sum_filter]
    simp [SD]
  have hRepr :
      (∑ x ∈ S, (7 + 3 * (if x = p then 1 else 0) +
          2 * (if x ∈ D then 1 else 0))) =
        7 * S.card + 3 + 2 * SD.card := by
    calc
      _ = (∑ x ∈ S, 7) +
          (∑ x ∈ S, 3 * (if x = p then 1 else 0)) +
          (∑ x ∈ S, 2 * (if x ∈ D then 1 else 0)) := by
            simp only [sum_add_distrib, add_assoc]
      _ = 7 * S.card + 3 + 2 * SD.card := by
            have hConst : (∑ x ∈ S, (7 : ℕ)) = 7 * S.card := by simp [Nat.mul_comm]
            have hP : (∑ x ∈ S, 3 * (if x = p then 1 else 0)) = 3 := by
              rw [← Finset.mul_sum, hPCount]
              simp
            have hD : (∑ x ∈ S, 2 * (if x ∈ D then 1 else 0)) = 2 * SD.card := by
              rw [← Finset.mul_sum, hDCount]
            rw [hConst, hP, hD]
  rw [hRepr] at hSum
  calc
    _ ≤ 7 * S.card + 3 + 2 * SD.card := hSum
    _ ≤ 7 * S.card + 5 := by
      have hDcap : 2 * SD.card ≤ 2 := Nat.mul_le_mul_left 2 hDSelected
      omega
    _ = 7 * (J ∩ H).card + 5 := rfl

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_retained_p_successor_m2_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hpv : Bare G p v) (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hJCard : J.card = 10) (hChain : EnlargementChain (ManyHigh.bareRow G v) J 2)
    (hpJ : p ∈ J) (hvNotJ : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let D := X.filter (fun x => spokes G H x = 6)
  let Q := (H \ X).erase p
  let S := J ∩ H
  let SD := S.filter (fun x => x ∈ D)
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hRows := rank_twelve_no_eight_noA_width_nine_omitted_grade_and_V_rows
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hClass := rank_twelve_no_eight_noA_width_nine_retained_p_high_classification
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hJInd hpJ
  have hpNotX : p ∉ X := by
    intro hpX
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hBudget.2.2 (by simpa [X, hWidth])
    have := hSelected p hpX
    omega
  have hQCard : Q.card = 3 := by
    have hYCard : (H \ X).card = 4 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hH, hWidth] at h
      simpa [X] using h
    have hpY : p ∈ H \ X := mem_sdiff.mpr ⟨hpH, hpNotX⟩
    simp [Q, card_erase_of_mem hpY, hYCard]
  have hRowsQ : ∀ q ∈ Q, bareDegree G q ≤ 9 ∧
      H.filter (Bare G q) = insert p D := by
    intro q hq
    exact hRows.1 q (by simpa [Q, X] using hq)
  have hDCard : D.card = 2 := by simpa [D, X] using hTypes.2.2.1
  have hSwidth : S.card ≤ 5 := by
    have hCount := enlargement_chain_high_count (H := H) hChain
    have hBase : (ManyHigh.bareRow G v ∩ H).card = 1 := by
      have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
      change (ManyHigh.bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
      have hv8 := (mem_filter.mp hvZ).2.1
      have hv7 := (mem_filter.mp hvZ).2.2
      omega
    have hpB : p ∈ ManyHigh.bareRow G v :=
      mem_filter.mpr ⟨mem_univ _, by
        refine ⟨hpv.1.symm, ?_⟩
        rintro ⟨w, hwv, hwp⟩
        exact hpv.2 ⟨w, hwp, hwv⟩⟩
    have hpBH : p ∈ ManyHigh.bareRow G v ∩ H := mem_inter.mpr ⟨hpB, hpH⟩
    have hBaseSet : ManyHigh.bareRow G v ∩ H = {p} := by
      have hEq := Finset.card_eq_one.mp hBase
      obtain ⟨a, ha⟩ := hEq
      have hap : a = p := by
        have : p ∈ ({a} : Finset (Fin 67)) := by simpa [← ha] using hpBH
        exact (Finset.mem_singleton.mp this).symm
      simpa [hap] using ha
    rw [hBaseSet] at hCount
    have hLost : ({p} \ J).card = 0 := by simp [hpJ]
    rw [hLost] at hCount
    simp at hCount
    change (J ∩ H).card ≤ 5
    omega
  have hDSelected : SD.card ≤ 2 := by
    have hSub : SD ⊆ D := fun _ hx => (mem_filter.mp hx).2
    exact (card_le_card hSub).trans_eq hDCard
  have hDGrade : ∀ x ∈ S, x ∈ D → bareDegree G x = 9 := by
    intro x _ hxD
    exact hTypes.2.2.2.2.1 x (filter_subset _ _ hxD) (mem_filter.mp hxD).2
  have hHighClass : ∀ x ∈ S, x = p ∨ x ∈ D ∨ bareDegree G x = 7 := by
    intro x hx
    have hxH : x ∈ H := (mem_inter.mp hx).2
    have hClass' := hClass x hx
    simpa [D, X] using hClass'
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hCenter : 6 ≤ bareContacts G J v := by
    have hpv' : Bare G v p := by
      refine ⟨hpv.1.symm, ?_⟩
      rintro ⟨w, hwv, hwp⟩
      exact hpv.2 ⟨w, hwp, hwv⟩
    have hpContact : 1 ≤ bareContacts G (J ∩ H) v := by
      have hpMem : p ∈ (J ∩ H).filter (Bare G v) :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ, hpH⟩, hpv'⟩
      have hPos : 0 < ((J ∩ H).filter (Bare G v)).card := card_pos.mpr ⟨p, hpMem⟩
      simpa [bareContacts] using hPos
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v =
      bareContacts G J v at hPart
    omega
  have hExCenter : 4 ≤ bareContacts G J v - 2 := by omega
  have hFloor : 63 ≤ effective G J :=
    effective_floor_at_local_ten ctx.fourFree ctx.no14 hJInd hLocal hJCard
  by_cases hDOne : SD.card ≤ (1 : ℕ)
  · have hHigh := retained_p_high_sum_bound_one_selected_D
      (D := D) hHighClass hp10 (mem_inter.mpr ⟨hpJ, hpH⟩)
      (by
        intro hpD
        exact hpNotX (filter_subset _ _ hpD)) hDGrade hDOne
    have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 65 := by
      have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
      change (∑ x ∈ J \ (J ∩ H), bareDegree G x) +
        (∑ x ∈ S, bareDegree G x) = ∑ x ∈ J, bareDegree G x at hSplit
      rw [sdiff_inter_self_left] at hSplit
      calc
        _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
        _ ≤ 5 * (J \ H).card + (7 * S.card + 5) := add_le_add hLowSum hHigh
        _ ≤ 65 := by
          have hCard := card_sdiff_add_card_inter J H
          change (J \ H).card + S.card = J.card at hCard
          rw [hJCard] at hCard
          have hS : S.card ≤ 5 := hSwidth
          omega
    have hExAll : 4 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
      have hOne := single_le_sum (s := univ \ J)
        (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
      exact le_trans hExCenter (by simpa using hOne)
    omega
  · have hDSelectedEq : SD.card = 2 := by omega
    have hSDsub : SD ⊆ D := fun _ hx => (mem_filter.mp hx).2
    have hSDEq : SD = D :=
      eq_of_subset_of_card_le hSDsub (by rw [hDSelectedEq, hDCard])
    have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 67 := by
      have hHigh := retained_p_high_sum_bound (I := I) (D := D) hHighClass hp10
        (mem_inter.mpr ⟨hpJ, hpH⟩) (by
          intro hpD
          exact hpNotX (filter_subset _ _ hpD)) hDGrade hDCard
      have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
      change (∑ x ∈ J \ (J ∩ H), bareDegree G x) +
        (∑ x ∈ S, bareDegree G x) = ∑ x ∈ J, bareDegree G x at hSplit
      rw [sdiff_inter_self_left] at hSplit
      calc
        _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
        _ ≤ 5 * (J \ H).card + (7 * S.card + 7) := add_le_add hLowSum hHigh
        _ ≤ 67 := by
          have hCard := card_sdiff_add_card_inter J H
          change (J \ H).card + S.card = J.card at hCard
          rw [hJCard] at hCard
          have hS : S.card ≤ 5 := hSwidth
          omega
    have hQoutside : Q ⊆ univ \ J := by
      intro q hq
      have hqNotJ : q ∉ J := by
        intro hqJ
        have hRow := (hRowsQ q hq).2
        have hpMem : p ∈ H.filter (Bare G q) := by rw [hRow]; exact mem_insert_self p D
        have hpBare := (mem_filter.mp hpMem).2
        exact hJInd hpJ hqJ (by
          intro he
          subst q
          exact G.irrefl hpBare.1.symm) hpBare.1.symm
      exact mem_sdiff.mpr ⟨mem_univ _, hqNotJ⟩
    have hQEx : 3 ≤ ∑ q ∈ Q, (bareContacts G J q - 2) := by
      have hEach : ∀ q ∈ Q, 1 ≤ bareContacts G J q - 2 := by
        intro q hq
        have hRow := (hRowsQ q hq).2
        have hSub : insert p D ⊆ J.filter (Bare G q) := by
          intro x hx
          rcases mem_insert.mp hx with hxP | hxD
          · subst x
            have hBare : p ∈ H.filter (Bare G q) := by
              simpa [hRow] using (mem_insert_self p D)
            exact mem_filter.mpr ⟨hpJ, (mem_filter.mp hBare).2⟩
          · have hxSD : x ∈ SD := by rw [hSDEq]; exact hxD
            have hxS := (mem_filter.mp hxSD).1
            have hxJ := (mem_inter.mp hxS).1
            have hxBare : x ∈ H.filter (Bare G q) := by rw [hRow]; exact mem_insert_of_mem hxD
            exact mem_filter.mpr ⟨hxJ, (mem_filter.mp hxBare).2⟩
        have hpNotD : p ∉ D := by
          intro hpD
          exact hpNotX (filter_subset _ _ hpD)
        have hIns : (insert p D).card = 3 := by simp [hpNotD, hDCard]
        have hContact : 3 ≤ bareContacts G J q := by
          have h := card_le_card hSub
          simpa [bareContacts, hIns] using h
        omega
      have h := sum_le_sum (s := Q) hEach
      simpa [hQCard] using h
    have hvNotQ : v ∉ Q := by
      intro hvQ
      have hvHX := (mem_sdiff.mp (mem_erase.mp hvQ).2).2
      have hvX : v ∈ X := (mem_filter.mp hvZ).1
      exact hvHX hvX
    let E := insert v Q
    have hEsub : E ⊆ univ \ J := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxQ
      · exact mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩
      · exact hQoutside hxQ
    have hExE : 7 ≤ ∑ x ∈ E, (bareContacts G J x - 2) := by
      rw [sum_insert hvNotQ]
      omega
    have hExAll : 7 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) :=
      le_trans hExE (sum_le_sum_of_subset_of_nonneg hEsub (fun _ _ _ => Nat.zero_le _))
    omega

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_retained_p_successor_m34_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67} {m : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hpv : Bare G p v)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hJCard : J.card = 8 + m)
    (hChain : EnlargementChain (ManyHigh.bareRow G v) J m)
    (hpJ : p ∈ J) (hvNotJ : v ∉ J)
    (hRetained : 7 - m ≤ bareContacts G (J \ H) v)
    (hm : m = 3 ∨ m = 4) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let D := X.filter (fun x => spokes G H x = 6)
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hClass := rank_twelve_no_eight_noA_width_nine_retained_p_high_classification
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hJInd hpJ
  have hDGrade : ∀ x ∈ J ∩ H, x ∈ D → bareDegree G x = 9 := by
    intro x _ hxD
    exact hTypes.2.2.2.2.1 x (filter_subset _ _ hxD) (mem_filter.mp hxD).2
  have hDCard : D.card = 2 := by simpa [D, X] using hTypes.2.2.1
  have hpNotD : p ∉ D := by
    intro hpD
    have hpX : p ∈ X := filter_subset _ _ hpD
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hBudget.2.2 (by simpa [X, hWidth])
    have := hSelected p hpX
    omega
  have hSwidth : (J ∩ H).card ≤ 1 + 2 * m := by
    have hBase : (ManyHigh.bareRow G v ∩ H).card = 1 := by
      have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
      change (ManyHigh.bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
      omega
    have hCount := enlargement_chain_high_count (H := H) hChain
    omega
  have hHighSum := retained_p_high_sum_bound (I := I) (D := D) hClass hp10
    (mem_inter.mpr ⟨hpJ, hpH⟩) hpNotD hDGrade hDCard
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ (if m = 3 then 76 else 85) := by
    have hPartition := sum_sdiff (f := bareDegree G)
      (show J ∩ H ⊆ J from inter_subset_left)
    have hDiff : J \ (J ∩ H) = J \ H := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hDiff] at hPartition
    change (∑ x ∈ J \ H, bareDegree G x) +
      (∑ x ∈ J ∩ H, bareDegree G x) = ∑ x ∈ J, bareDegree G x at hPartition
    have hLowCard : (J \ H).card = J.card - (J ∩ H).card := by
      have h := card_sdiff_add_card_inter J H
      omega
    rw [hLowCard] at hLowSum
    rw [← hPartition]
    rcases hm with hm | hm
    · subst m
      rw [hJCard] at hLowSum
      have hSbound : (J ∩ H).card ≤ 7 := by omega
      calc
        _ ≤ 5 * (11 - (J ∩ H).card) +
            (7 * (J ∩ H).card + 7) := add_le_add hLowSum hHighSum
        _ ≤ 76 := by omega
    · subst m
      rw [hJCard] at hLowSum
      have hSbound : (J ∩ H).card ≤ 9 := by omega
      calc
        _ ≤ 5 * (12 - (J ∩ H).card) +
            (7 * (J ∩ H).card + 7) := add_le_add hLowSum hHighSum
        _ ≤ 85 := by omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hCenter : 7 - m + 1 ≤ bareContacts G J v := by
    have hpv' : Bare G v p := by
      refine ⟨hpv.1.symm, ?_⟩
      rintro ⟨w, hwv, hwp⟩
      exact hpv.2 ⟨w, hwp, hwv⟩
    have hpContact : 1 ≤ bareContacts G (J ∩ H) v := by
      have hpMem : p ∈ (J ∩ H).filter (Bare G v) :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ, hpH⟩, hpv'⟩
      have hPos : 0 < ((J ∩ H).filter (Bare G v)).card :=
        card_pos.mpr ⟨p, hpMem⟩
      simpa [bareContacts] using hPos
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v =
      bareContacts G J v at hPart
    omega
  have hEx : 7 - m - 1 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    have hvEx : 7 - m - 1 ≤ bareContacts G J v - 2 := by omega
    exact le_trans hvEx (by simpa using hOne)
  rcases hm with hm | hm
  · subst m
    have hFloor : 74 ≤ effective G J :=
      effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJInd hLocal (by omega)
    simp at hRawUpper
    omega
  · subst m
    have hFloor : 84 ≤ effective G J :=
      effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJInd hLocal (by omega)
    simp at hRawUpper
    omega

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_dropped_p_successor_m2_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hpv : Bare G p v)
    (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJCard : J.card = 10)
    (hChain : EnlargementChain (ManyHigh.bareRow G v) J 2)
    (hpNotJ : p ∉ J) (hvNotJ : v ∉ J)
    (hRetained : 5 ≤ bareContacts G (J \ H) v) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let D := X.filter (fun x => spokes G H x = 6)
  let Q := (H \ X).erase p
  let S := J ∩ H
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hRows := rank_twelve_no_eight_noA_width_nine_omitted_grade_and_V_rows
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hpNotX : p ∉ X := by
    intro hpX
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hBudget.2.2 (by simpa [X, hWidth])
    have := hSelected p hpX
    omega
  have hQCard : Q.card = 3 := by
    have hYCard : (H \ X).card = 4 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hH, hWidth] at h
      simpa [X] using h
    have hpY : p ∈ H \ X := mem_sdiff.mpr ⟨hpH, hpNotX⟩
    simp [Q, card_erase_of_mem hpY, hYCard]
  have hRowsQ : ∀ q ∈ Q, bareDegree G q ≤ 9 ∧
      H.filter (Bare G q) = insert p D := by
    intro q hq
    have hq' : q ∈ (H \ X).erase p := by simpa [Q] using hq
    exact hRows.1 q hq'
  have hDCard : D.card = 2 := by simpa [D, X] using hTypes.2.2.1
  have hZCard : Z.card = 3 := by simpa [Z, X] using hTypes.1
  have hDsubset : D ⊆ X := filter_subset _ _
  have hZsubset : Z ⊆ X := filter_subset _ _
  have hSwidth : S.card ≤ 4 := by
    have hBhigh : (ManyHigh.bareRow G v ∩ H) = {p} := by
      have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
      have hBcard : (ManyHigh.bareRow G v ∩ H).card = 1 := by
        change (ManyHigh.bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
        omega
      have hpB : p ∈ ManyHigh.bareRow G v :=
        mem_filter.mpr ⟨mem_univ _, by
          refine ⟨hpv.1.symm, ?_⟩
          rintro ⟨w, hwv, hwp⟩
          exact hpv.2 ⟨w, hwp, hwv⟩⟩
      have hpBH : p ∈ ManyHigh.bareRow G v ∩ H := mem_inter.mpr ⟨hpB, hpH⟩
      have hEq := Finset.card_eq_one.mp hBcard
      obtain ⟨a, ha⟩ := hEq
      have hap : a = p := by
        have : p ∈ ({a} : Finset (Fin 67)) := by simpa [← ha] using hpBH
        exact (Finset.mem_singleton.mp this).symm
      simpa [hap] using ha
    have hDisj : ∀ x, x ∈ S → x ∈ ManyHigh.bareRow G v → False := by
      intro x hxS hxB
      have hxH := (mem_inter.mp hxS).2
      have hxBH : x ∈ ManyHigh.bareRow G v ∩ H := mem_inter.mpr ⟨hxB, hxH⟩
      rw [hBhigh] at hxBH
      have hxEq := Finset.mem_singleton.mp hxBH
      subst x
      exact hpNotJ (mem_inter.mp hxS).1
    have hNew := (enlargement_chain_bounds hChain).2.2
    have hSub : S ⊆ J \ ManyHigh.bareRow G v := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, by
        intro hxB
        exact hDisj x hx hxB⟩
    exact (card_le_card hSub).trans (by simpa using hNew)
  have hPoint : ∀ x ∈ S,
      bareDegree G x ≤ 8 + (if x ∈ D ∪ Q then 1 else 0) := by
    intro x hxS
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxne : x ≠ p := by
      intro he
      subst x
      exact hpNotJ hxJ
    by_cases hxX : x ∈ X
    · by_cases hxD : x ∈ D
      · have hx9 := hTypes.2.2.2.2.1 x hxX (mem_filter.mp hxD).2
        have hxIn : x ∈ D ∪ Q := mem_union.mpr (Or.inl hxD)
        simp [hxIn, hx9]
      · have hcge := hTypes.2.2.2.2.2.2.2 x hxX
        have hcmax := hSp x hxH
        have hxnot6 : spokes G H x ≠ 6 := by
          intro he
          exact hxD (mem_filter.mpr ⟨hxX, he⟩)
        have hx7 : spokes G H x = 7 := by omega
        by_cases hxZ : x ∈ Z
        · have hx8 := hTypes.2.2.2.1 x hxX hxZ
          have hxQ : x ∉ Q := by
            intro hxQ
            exact (mem_sdiff.mp (mem_erase.mp hxQ).2).2 hxX
          have hxNot : x ∉ D ∪ Q := by
            intro hx
            rcases mem_union.mp hx with hd | hq
            · exact hxD hd
            · exact hxQ hq
          simp [hxNot, hx8]
        · have hx7deg := hTypes.2.2.2.2.2.1 x hxX hx7 hxZ
          omega
    · have hxQ : x ∈ Q := by
        have hxY : x ∈ H \ X := mem_sdiff.mpr ⟨hxH, hxX⟩
        exact mem_erase.mpr ⟨hxne, hxY⟩
      have hx9 := (hRowsQ x hxQ).1
      simp [hxQ, hx9]
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 8 * S.card + 3 := by
    have hUpper := sum_le_sum (s := S) hPoint
    have hIndicator : (∑ x ∈ S, if x ∈ D ∪ Q then 1 else 0) = (S ∩ (D ∪ Q)).card := by
      rw [← sum_filter]
      have hEq : S.filter (fun x => x ∈ D ∪ Q) = S ∩ (D ∪ Q) := by
        ext x
        simp only [mem_filter, mem_inter]
      rw [hEq]
      simp
    have hQorD : (S ∩ (D ∪ Q)).card ≤ 3 := by
      by_cases hSD : (S ∩ D).Nonempty
      · have hSQ : S ∩ Q = ∅ := by
          ext q
          constructor
          · intro hq
            obtain ⟨d, hd⟩ := hSD
            have hdS := (mem_inter.mp hd).1
            have hdD := (mem_inter.mp hd).2
            have hqS := (mem_inter.mp hq).1
            have hqQ := (mem_inter.mp hq).2
            have hqRow := (hRowsQ q hqQ).2
            have hdBare : d ∈ H.filter (Bare G q) := by
              rw [hqRow]
              exact mem_insert_of_mem hdD
            have hqd := (mem_filter.mp hdBare).2
            have hdq : Bare G d q := by
              refine ⟨hqd.1.symm, ?_⟩
              rintro ⟨w, hwd, hwq⟩
              exact hqd.2 ⟨w, hwq, hwd⟩
            have hdqne : d ≠ q := by
              intro he
              subst q
              exact G.irrefl hdq.1
            exact False.elim (hJInd (mem_inter.mp hdS).1 (mem_inter.mp hqS).1 hdqne hdq.1)
          · intro hq
            simp at hq
        have hSub : S ∩ (D ∪ Q) ⊆ D := by
          intro x hx
          rcases mem_inter.mp hx with ⟨hxS, hxU⟩
          rcases mem_union.mp hxU with hxD | hxQ
          · exact hxD
          · have : x ∈ S ∩ Q := mem_inter.mpr ⟨hxS, hxQ⟩
            rw [hSQ] at this
            simp at this
        exact (card_le_card hSub).trans (by rw [hDCard]; omega)
      · have hNoSD : S ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSD
        have hSub : S ∩ (D ∪ Q) ⊆ Q := by
          intro x hx
          rcases mem_inter.mp hx with ⟨hxS, hxU⟩
          rcases mem_union.mp hxU with hxD | hxQ
          · have : x ∈ S ∩ D := mem_inter.mpr ⟨hxS, hxD⟩
            rw [hNoSD] at this
            simp at this
          · exact hxQ
        exact (card_le_card hSub).trans (by rw [hQCard])
    have hConstant : (∑ x ∈ S, (8 : ℕ)) = 8 * S.card := by simp [Nat.mul_comm]
    rw [sum_add_distrib, hConstant, hIndicator] at hUpper
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 65 := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) +
      (∑ x ∈ S, bareDegree G x) = ∑ x ∈ J, bareDegree G x at hSplit
    rw [sdiff_inter_self_left] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + (8 * S.card + 3) := add_le_add hLowSum hHighSum
      _ ≤ 65 := by
        have hCard := card_sdiff_add_card_inter J H
        change (J \ H).card + S.card = J.card at hCard
        rw [hJCard] at hCard
        have hSbound : S.card ≤ 4 := hSwidth
        omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hCenter : 5 ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v =
      bareContacts G J v at hPart
    omega
  have hEx : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    have hvEx : 3 ≤ bareContacts G J v - 2 := by omega
    exact le_trans hvEx (by simpa using hOne)
  have hFloor : 63 ≤ effective G J :=
    effective_floor_at_local_ten ctx.fourFree ctx.no14 hJInd hLocal hJCard
  omega

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_dropped_p_successor_m34_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {p v : Fin 67} {m : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hpv : Bare G p v) (hJInd : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hJCard : J.card = 8 + m)
    (hChain : EnlargementChain (ManyHigh.bareRow G v) J m)
    (hpNotJ : p ∉ J) (hvNotJ : v ∉ J)
    (hRetained : 7 - m ≤ bareContacts G (J \ H) v)
    (hm : m = 3 ∨ m = 4) : False := by
  let X := I ∩ H
  let Z := X.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)
  let D := X.filter (fun x => spokes G H x = 6)
  let Q := (H \ X).erase p
  let S := J ∩ H
  have hTypes := rank_twelve_no_eight_noA_width_nine_exact_selected_types
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hRows := rank_twelve_no_eight_noA_width_nine_omitted_grade_and_V_rows
    ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10
  have hpNotX : p ∉ X := by
    intro hpX
    have hBudget := rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hI12
    have hSelected := hBudget.2.2 (by simpa [X, hWidth])
    have := hSelected p hpX
    omega
  have hQCard : Q.card = 3 := by
    have hYCard : (H \ X).card = 4 := by
      have h := card_sdiff_of_subset (show X ⊆ H from inter_subset_right)
      rw [hH, hWidth] at h
      simpa [X] using h
    have hpY : p ∈ H \ X := mem_sdiff.mpr ⟨hpH, hpNotX⟩
    simp [Q, card_erase_of_mem hpY, hYCard]
  have hRowsQ : ∀ q ∈ Q, bareDegree G q ≤ 9 ∧
      H.filter (Bare G q) = insert p D := by
    intro q hq
    exact hRows.1 q (by simpa [Q, X] using hq)
  have hDCard : D.card = 2 := by simpa [D, X] using hTypes.2.2.1
  have hZCard : Z.card = 3 := by simpa [Z, X] using hTypes.1
  have hv8 : bareDegree G v = 8 := (mem_filter.mp hvZ).2.1
  have hv7 : spokes G H v = 7 := (mem_filter.mp hvZ).2.2
  have hSwidth : S.card ≤ 2 * m := by
    have hBhigh : ManyHigh.bareRow G v ∩ H = {p} := by
      have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
      have hBcard : (ManyHigh.bareRow G v ∩ H).card = 1 := by
        change (ManyHigh.bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
        omega
      have hpB : p ∈ ManyHigh.bareRow G v :=
        mem_filter.mpr ⟨mem_univ _, by
          refine ⟨hpv.1.symm, ?_⟩
          rintro ⟨w, hwv, hwp⟩
          exact hpv.2 ⟨w, hwp, hwv⟩⟩
      have hpBH : p ∈ ManyHigh.bareRow G v ∩ H := mem_inter.mpr ⟨hpB, hpH⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hBcard
      have hap : a = p := by
        have : p ∈ ({a} : Finset (Fin 67)) := by simpa [← ha] using hpBH
        exact (Finset.mem_singleton.mp this).symm
      simpa [hap] using ha
    have hDisj : ∀ x, x ∈ S → x ∈ ManyHigh.bareRow G v → False := by
      intro x hxS hxB
      have hxBH : x ∈ ManyHigh.bareRow G v ∩ H :=
        mem_inter.mpr ⟨hxB, (mem_inter.mp hxS).2⟩
      rw [hBhigh] at hxBH
      have hxEq := Finset.mem_singleton.mp hxBH
      subst x
      exact hpNotJ (mem_inter.mp hxS).1
    have hNew := (enlargement_chain_bounds hChain).2.2
    have hSub : S ⊆ J \ ManyHigh.bareRow G v := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, by
        intro hxB
        exact hDisj x hx hxB⟩
    exact (card_le_card hSub).trans (by simpa using hNew)
  have hPoint : ∀ x ∈ S,
      bareDegree G x ≤ 7 + 2 * (if x ∈ D ∪ Q then 1 else 0) +
        (if x ∈ Z then 1 else 0) := by
    intro x hxS
    have hxJ := (mem_inter.mp hxS).1
    have hxH := (mem_inter.mp hxS).2
    have hxne : x ≠ p := by
      intro he
      subst x
      exact hpNotJ hxJ
    by_cases hxX : x ∈ X
    · by_cases hxD : x ∈ D
      · have hx9 := hTypes.2.2.2.2.1 x hxX (mem_filter.mp hxD).2
        have hxIn : x ∈ D ∪ Q := mem_union.mpr (Or.inl hxD)
        simp [hxIn, hx9]
      · have hcge := hTypes.2.2.2.2.2.2.2 x hxX
        have hcmax := hSp x hxH
        have hxnot6 : spokes G H x ≠ 6 := by
          intro he
          exact hxD (mem_filter.mpr ⟨hxX, he⟩)
        have hx7 : spokes G H x = 7 := by omega
        by_cases hxZ : x ∈ Z
        · have hx8 := hTypes.2.2.2.1 x hxX hxZ
          have hxQ : x ∉ Q := by
            intro hxQ
            exact (mem_sdiff.mp (mem_erase.mp hxQ).2).2 hxX
          have hxNot : x ∉ D ∪ Q := by
            intro hx
            rcases mem_union.mp hx with hd | hq
            · exact hxD hd
            · exact hxQ hq
          simp [hxNot, hxZ, hx8]
        · have hx7deg := hTypes.2.2.2.2.2.1 x hxX hx7 hxZ
          omega
    · have hxQ : x ∈ Q := by
        have hxY : x ∈ H \ X := mem_sdiff.mpr ⟨hxH, hxX⟩
        exact mem_erase.mpr ⟨hxne, hxY⟩
      have hx9 := (hRowsQ x hxQ).1
      have hxZ : x ∉ Z := by
        intro hxZ
        exact (mem_sdiff.mp (mem_erase.mp hxQ).2).2 (filter_subset _ _ hxZ)
      have hxA : x ∈ D ∪ Q := mem_union.mpr (Or.inr hxQ)
      simpa [hxA, hxZ] using hx9
  have hAcount : (S ∩ (D ∪ Q)).card ≤ 3 := by
    by_cases hSD : (S ∩ D).Nonempty
    · have hSQ : S ∩ Q = ∅ := by
        ext q
        constructor
        · intro hq
          obtain ⟨d, hd⟩ := hSD
          have hdS := (mem_inter.mp hd).1
          have hdD := (mem_inter.mp hd).2
          have hqS := (mem_inter.mp hq).1
          have hqQ := (mem_inter.mp hq).2
          have hqRow := (hRowsQ q hqQ).2
          have hdBare : d ∈ H.filter (Bare G q) := by
            rw [hqRow]
            exact mem_insert_of_mem hdD
          have hqd := (mem_filter.mp hdBare).2
          have hdq : Bare G d q := by
            refine ⟨hqd.1.symm, ?_⟩
            rintro ⟨w, hwd, hwq⟩
            exact hqd.2 ⟨w, hwq, hwd⟩
          have hdqne : d ≠ q := by
            intro he
            subst q
            exact G.irrefl hdq.1
          exact False.elim
            (hJInd (mem_inter.mp hdS).1 (mem_inter.mp hqS).1 hdqne hdq.1)
        · intro hq
          simp at hq
      have hSub : S ∩ (D ∪ Q) ⊆ D := by
        intro x hx
        rcases mem_inter.mp hx with ⟨hxS, hxU⟩
        rcases mem_union.mp hxU with hxD | hxQ
        · exact hxD
        · have : x ∈ S ∩ Q := mem_inter.mpr ⟨hxS, hxQ⟩
          rw [hSQ] at this
          simp at this
      exact (card_le_card hSub).trans (by rw [hDCard]; omega)
    · have hNoSD : S ∩ D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSD
      have hSub : S ∩ (D ∪ Q) ⊆ Q := by
        intro x hx
        rcases mem_inter.mp hx with ⟨hxS, hxU⟩
        rcases mem_union.mp hxU with hxD | hxQ
        · have : x ∈ S ∩ D := mem_inter.mpr ⟨hxS, hxD⟩
          rw [hNoSD] at this
          simp at this
        · exact hxQ
      exact (card_le_card hSub).trans (by rw [hQCard])
  have hZcount : (S ∩ Z).card ≤ 2 := by
    have hvZ' : v ∈ Z := by simpa [Z, X] using hvZ
    have hvNotS : v ∉ S := by
      intro hvS
      exact hvNotJ (mem_inter.mp hvS).1
    have hSub : S ∩ Z ⊆ Z.erase v := by
      intro x hx
      have hxS := (mem_inter.mp hx).1
      have hxZ := (mem_inter.mp hx).2
      have hxne : x ≠ v := by
        intro he
        subst x
        exact hvNotS hxS
      exact mem_erase.mpr ⟨hxne, hxZ⟩
    have hCardErase : (Z.erase v).card = 2 := by rw [card_erase_of_mem hvZ']; omega
    exact (card_le_card hSub).trans_eq hCardErase
  have hHighSum : (∑ x ∈ S, bareDegree G x) ≤ 7 * S.card + 8 := by
    have hUpper := sum_le_sum (s := S) hPoint
    have hAindicator :
        (∑ x ∈ S, if x ∈ D ∪ Q then 1 else 0) = (S ∩ (D ∪ Q)).card := by
      rw [← sum_filter]
      have hEq : S.filter (fun x => x ∈ D ∪ Q) = S ∩ (D ∪ Q) := by
        ext x
        simp only [mem_filter, mem_inter]
      rw [hEq]
      simp
    have hAweighted :
        (∑ x ∈ S, 2 * (if x ∈ D ∪ Q then 1 else 0)) =
          2 * (S ∩ (D ∪ Q)).card := by
      rw [← Finset.mul_sum, hAindicator]
    have hZindicator : (∑ x ∈ S, if x ∈ Z then 1 else 0) = (S ∩ Z).card := by
      rw [← sum_filter]
      have hEq : S.filter (fun x => x ∈ Z) = S ∩ Z := by
        ext x
        simp only [mem_filter, mem_inter]
      rw [hEq]
      simp
    have hConstant : (∑ x ∈ S, (7 : ℕ)) = 7 * S.card := by simp [Nat.mul_comm]
    rw [sum_add_distrib, sum_add_distrib, hConstant, hAweighted, hZindicator] at hUpper
    omega
  have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ x ∈ J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (J \ H).card := by simp [Nat.mul_comm]
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ (if m = 3 then 75 else 84) := by
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) +
      (∑ x ∈ S, bareDegree G x) = ∑ x ∈ J, bareDegree G x at hSplit
    rw [sdiff_inter_self_left] at hSplit
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hSplit.symm
      _ ≤ 5 * (J \ H).card + (7 * S.card + 8) := add_le_add hLowSum hHighSum
      _ ≤ (if m = 3 then 75 else 84) := by
        have hCard := card_sdiff_add_card_inter J H
        change (J \ H).card + S.card = J.card at hCard
        rw [hJCard] at hCard
        rcases hm with hm | hm
        · subst m
          have hS : S.card ≤ 6 := by simpa using hSwidth
          simp
          omega
        · subst m
          have hS : S.card ≤ 8 := by simpa using hSwidth
          simp
          omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJInd
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hCenter : 7 - m ≤ bareContacts G J v := by
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    change bareContacts G (J \ H) v + bareContacts G (J ∩ H) v =
      bareContacts G J v at hPart
    omega
  have hEx : 7 - m - 2 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have hOne := single_le_sum (s := univ \ J)
      (f := fun x => bareContacts G J x - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ _, hvNotJ⟩)
    have hvEx : 7 - m - 2 ≤ bareContacts G J v - 2 := by omega
    exact le_trans hvEx (by simpa using hOne)
  rcases hm with hm | hm
  · subst m
    have hFloor : 74 ≤ effective G J :=
      effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJInd hLocal (by omega)
    simp at hRawUpper
    omega
  · subst m
    have hFloor : 84 ≤ effective G J :=
      effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJInd hLocal (by omega)
    simp at hRawUpper
    omega

open Classical in
theorem rank_twelve_no_eight_noA_width_nine_grade_ten_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hNoA : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hz : ((I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card ≤ 3)
    (hWidth : (I ∩ H).card = 9) (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvZ : v ∈ (I ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7))
    (hpv : Bare G p v) : False := by
  have hv8 : bareDegree G v = 8 := (mem_filter.mp hvZ).2.1
  have hv7 : spokes G H v = 7 := (mem_filter.mp hvZ).2.2
  obtain ⟨J, m, hJInd, hLocal, hChain, hJCard, hm4, hJHigh, hmPos, hRetained, hvNotJ⟩ :=
    rank_twelve_no_eight_noA_width_nine_V_leaf_local_successor_profile
      ctx hAlpha hv8 hv7 hpH hpv
  have hmCase : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  by_cases hpJ : p ∈ J
  · rcases hmCase with hm1 | hm2 | hm3 | hm4
    · exact rank_twelve_no_eight_noA_width_nine_V_local_nine_successor_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hvZ hpv hJInd hLocal
        (by simpa [hm1] using hJCard) (by simpa [hm1] using hChain) hpJ hvNotJ
        (by rw [hm1] at hRetained; omega)
    · exact rank_twelve_no_eight_noA_width_nine_retained_p_successor_m2_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hvZ hpv hJInd hLocal
        (by simpa [hm2] using hJCard) (by simpa [hm2] using hChain) hpJ hvNotJ
        (by rw [hm2] at hRetained; omega)
    · exact rank_twelve_no_eight_noA_width_nine_retained_p_successor_m34_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hv8 hv7 hpv hJInd hLocal
        hJCard hChain hpJ hvNotJ hRetained (Or.inl hm3)
    · exact rank_twelve_no_eight_noA_width_nine_retained_p_successor_m34_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hv8 hv7 hpv hJInd hLocal
        hJCard hChain hpJ hvNotJ hRetained (Or.inr hm4)
  · rcases hmCase with hm1 | hm2 | hm3 | hm4
    · exact rank_twelve_no_eight_noA_width_nine_p_dropped_local_nine_impossible
        ctx hH hAlpha hSp hNoA hv8 hv7 hpH hpv hJInd hLocal
        (by simpa [hm1] using hJCard) (by simpa [hm1] using hChain) hpJ hvNotJ
    · exact rank_twelve_no_eight_noA_width_nine_dropped_p_successor_m2_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hv8 hv7 hpv hJInd hLocal
        (by simpa [hm2] using hJCard) (by simpa [hm2] using hChain) hpJ hvNotJ
        (by rw [hm2] at hRetained; omega)
    · exact rank_twelve_no_eight_noA_width_nine_dropped_p_successor_m34_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hvZ hpv hJInd hLocal
        hJCard hChain hpJ hvNotJ hRetained (Or.inl hm3)
    · exact rank_twelve_no_eight_noA_width_nine_dropped_p_successor_m34_impossible
        ctx hH hAlpha hSp hNoA hI hI12 hz hWidth hpH hp10 hvZ hpv hJInd hLocal
        hJCard hChain hpJ hvNotJ hRetained (Or.inr hm4)

end Erdos151.Order67

#print axioms Erdos151.Order67.retained_p_high_sum_bound
#print axioms Erdos151.Order67.retained_p_high_sum_bound_one_selected_D
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_width_nine_retained_p_successor_m2_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_width_nine_retained_p_successor_m34_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_width_nine_dropped_p_successor_m2_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_width_nine_dropped_p_successor_m34_impossible
#print axioms Erdos151.Order67.rank_twelve_no_eight_noA_width_nine_grade_ten_impossible
