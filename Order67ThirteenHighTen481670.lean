import Order67ThirteenHighTenJointHighGrade
import Order67ThirteenHighTenJointDegreeRefinement
import Order67ThirteenHighTenJointWeights
import Order67ThirteenHighTenJointProbe
import Order67ThirteenHighTenJointProjection
import Order67ThirteenHighTenTriangleCode
import Order67EightHighNineGrades

/-! A checked finish for labelled residual shape 481670. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)
open ElevenHighThirteen (effective spokes lows)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

abbrev Shape481670 : SimpleGraph (Fin 13) :=
  graphOfTriangleCode 13 0x00fe61e1811124940000

def shape481670GradeCap (i : Fin 13) : ℕ := if i.val < 10 then 9 else 10

private def shape481670Hubs : Finset (Fin 13) :=
  {⟨10, by decide⟩, ⟨11, by decide⟩, ⟨12, by decide⟩}

private theorem shape481670_cap_formula (i : Fin 13) :
    shape481670GradeCap i = 9 + (if i ∈ shape481670Hubs then 1 else 0) := by
  fin_cases i <;> decide

private theorem shape481670_four_support_cap (S : Finset (Fin 13))
    (hS : S.card = 4)
    (hNoKL : ¬ ((⟨10, by decide⟩ : Fin 13) ∈ S ∧ (⟨11, by decide⟩ : Fin 13) ∈ S)) :
    (∑ j ∈ S, shape481670GradeCap j) ≤ 38 := by
  have hHubCard : shape481670Hubs.card = 3 := by decide
  have hIntersect : (S ∩ shape481670Hubs).card ≤ 2 := by
    by_contra h
    have hUpper : (S ∩ shape481670Hubs).card ≤ 3 := by
      rw [← hHubCard]
      exact card_le_card inter_subset_right
    have hEqCard : (S ∩ shape481670Hubs).card = 3 := by omega
    have h10 : (⟨10, by decide⟩ : Fin 13) ∈ S := by
      by_contra hNot
      have hSub : S ∩ shape481670Hubs ⊆ shape481670Hubs.erase ⟨10, by decide⟩ := by
        intro j hj
        have hjH := (mem_inter.mp hj).2
        have hne : j ≠ (⟨10, by decide⟩ : Fin 13) := by
          intro heq
          subst j
          exact hNot (mem_inter.mp hj).1
        exact mem_erase.mpr ⟨hne,hjH⟩
      have hErase : (shape481670Hubs.erase ⟨10, by decide⟩).card = 2 := by decide
      have := (card_le_card hSub).trans_eq hErase
      omega
    have h11 : (⟨11, by decide⟩ : Fin 13) ∈ S := by
      by_contra hNot
      have hSub : S ∩ shape481670Hubs ⊆ shape481670Hubs.erase ⟨11, by decide⟩ := by
        intro j hj
        have hjH := (mem_inter.mp hj).2
        have hne : j ≠ (⟨11, by decide⟩ : Fin 13) := by
          intro heq
          subst j
          exact hNot (mem_inter.mp hj).1
        exact mem_erase.mpr ⟨hne,hjH⟩
      have hErase : (shape481670Hubs.erase ⟨11, by decide⟩).card = 2 := by decide
      have := (card_le_card hSub).trans_eq hErase
      omega
    exact hNoKL ⟨h10,h11⟩
  have hCapSum : (∑ j ∈ S, shape481670GradeCap j) = 9 * S.card + (S ∩ shape481670Hubs).card := by
    calc
      _ = ∑ j ∈ S, (9 + if j ∈ shape481670Hubs then 1 else 0) := by
        apply sum_congr rfl
        intro j _
        exact shape481670_cap_formula j
      _ = 9 * S.card + (S ∩ shape481670Hubs).card := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.mul_comm]
        have hFilter : S.filter (fun j => j ∈ shape481670Hubs) = S ∩ shape481670Hubs := by
          ext j
          simp [and_comm]
        rw [← sum_filter]
        simp [hFilter]
  rw [hCapSum,hS]
  omega

private theorem shape481670_extra_capacity :
    ∀ i : Fin 13, i.val < 4 →
      (Finset.univ.filter (fun j : Fin 13 => ¬ Shape481670.Adj i j ∧
        ∀ k : Fin 13, Shape481670.Adj i k → ¬ Shape481670.Adj j k)).card ≤ 1 := by
  decide

private theorem shape481670_data (i : Fin 13) (hi : i.val < 4) :
    (Finset.univ.filter (Shape481670.Adj i)).card = 3 := by
  fin_cases i <;> norm_num at hi <;> decide

private def shape481670Neighbors (i : Fin 13) : Finset (Fin 13) :=
  if i.val = 0 then {9,11,12} else
  if i.val = 1 then {8,11,12} else
  if i.val = 2 then {7,10,12} else
  if i.val = 3 then {6,10,12} else
  if i.val = 4 then {8,9,12} else
  if i.val = 5 then {6,7,12} else
  if i.val = 6 then {3,5,11} else
  if i.val = 7 then {2,5,11} else
  if i.val = 8 then {1,4,10} else
  if i.val = 9 then {0,4,10} else
  if i.val = 10 then {2,3,8,9,11} else
  if i.val = 11 then {0,1,6,7,10} else
  {0,1,2,3,4,5}

private theorem shape481670_neighbor_set (i : Fin 13) (hi : i.val < 4) :
    Finset.univ.filter (Shape481670.Adj i) = shape481670Neighbors i := by
  fin_cases i <;> norm_num at hi <;> decide

private theorem shape481670_low_degree (i : Fin 13) (hi : i.val < 10) :
    (Finset.univ.filter (Shape481670.Adj i)).card = 3 := by
  fin_cases i <;> norm_num at hi <;> decide

private theorem shape481670_neighbor_cap_sum (i : Fin 13) (hi : i.val < 4) :
    (∑ j ∈ Finset.univ.filter (Shape481670.Adj i), shape481670GradeCap j) = 29 := by
  rw [shape481670_neighbor_set i hi]
  fin_cases i <;> norm_num at hi <;> decide

private theorem shape481670_labeled_contacts
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, Shape481670.Adj i j ↔ Bare G (e i) (e j)) (i : Fin 13) :
    bareContacts G H (e i) = (Finset.univ.filter (Shape481670.Adj i)).card := by
  have h := labeled_contacts (G := G) (e := e) hAdj Finset.univ i
  rw [hImage] at h
  exact h.symm

private theorem shape481670_label_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, Shape481670.Adj i j ↔ Bare G (e i) (e j)) (i : Fin 13) :
    bareDegree G (e i) ≤ shape481670GradeCap i := by
  have hTop := (bare_degree_le_independence_number G (e i)).trans_eq hAlpha
  by_cases hi : i.val < 10
  · have hContacts := shape481670_labeled_contacts hImage hAdj i
    have hDegree := shape481670_low_degree i hi
    by_cases hb : bareDegree G (e i) = 10
    · have hFive := grade_ten_needs_five_high_bare_contacts (ctx := ctx) hAlpha hb
      rw [hContacts,hDegree] at hFive
      omega
    · have h9 : bareDegree G (e i) ≤ 9 := by omega
      simpa [shape481670GradeCap,hi] using h9
  · simpa [shape481670GradeCap,hi] using hTop

private theorem shape481670_selected_labels_row
    {G : SimpleGraph (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hAdj : ∀ i j, Shape481670.Adj i j ↔ Bare G (e i) (e j)) (i : Fin 13) :
    selectedLabels e (bareRow G (e i)) = Finset.univ.filter (Shape481670.Adj i) := by
  ext j
  simp only [selectedLabels, mem_filter, mem_univ, true_and]
  change (e j ∈ bareRow G (e i)) ↔ Shape481670.Adj i j
  simp only [bareRow, mem_filter, mem_univ, true_and]
  exact (hAdj i j).symm

private theorem shape481670_selected_labels_card
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hImage : Finset.univ.map e = H) (J : Finset (Fin 67)) :
    (selectedLabels e J).card = (J ∩ H).card := by
  rw [← selectedLabels_map (J := J) hImage, card_map]

private theorem shape481670_grade_bonus_labels
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (hImage : Finset.univ.map e = H) (J : Finset (Fin 67)) :
    gradeBonus G H J =
      ∑ i ∈ selectedLabels e J, (bareDegree G (e i) - 5) := by
  unfold gradeBonus
  rw [← selectedLabels_map (J := J) hImage, sum_map]

private theorem shape481670_grade_ten_pure
    {G : SimpleGraph (Fin 67)} {y : Fin 67} (hAlpha : G.indepNum = 10)
    (hy10 : bareDegree G y = 10) : PureAt G y := by
  apply pure_of_no_independent_nonbare_neighbour
  intro T hT hTi
  have h := independent_extras_grade_budget (G := G) (x := y) hAlpha hTi hT
  change bareDegree G y + T.card ≤ 10 at h
  rw [hy10] at h
  omega

private def shape481670AdjustedCap (i : Fin 13) : ℕ :=
  if i.val < 4 then 8 else shape481670GradeCap i

private theorem shape481670_hub_adjusted_cap_sum (i : Fin 13)
    (hi : i.val = 10 ∨ i.val = 11 ∨ i.val = 12) :
    (∑ j ∈ Finset.univ.filter (Shape481670.Adj i), shape481670AdjustedCap j) =
      if i.val = 12 then 50 else 44 := by
  fin_cases i <;> norm_num at hi <;> decide

theorem shape481670_no_grade_nine_low_center
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, Shape481670.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hi : i.val < 4) (hi9 : bareDegree G (e i) = 9) : False := by
  classical
  let x := e i
  let I := bareRow G x
  have hxH : x ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have hxI : x ∉ I := by
    intro hx
    exact (mem_filter.mp hx).2.1.ne rfl
  have hIind : G.IsIndepSet I := bare_row_independent x
  have hIcard : I.card = 9 := (bare_row_card (G := G) x).trans hi9
  have hRoot : x ∈ H \ I := mem_sdiff.mpr ⟨hxH,hxI⟩
  have hLabels : selectedLabels e I = Finset.univ.filter (Shape481670.Adj i) :=
    shape481670_selected_labels_row hAdj i
  have hShapeCard := shape481670_data i hi
  have hIHighCard : (I ∩ H).card = 3 := by
    have h := shape481670_selected_labels_card (G := G) hImage I
    rw [hLabels,hShapeCard] at h
    exact h.symm
  have hRootHigh : bareContacts G H x = 3 := by
    simpa [x] using shape481670_labeled_contacts hImage hAdj i |>.trans (by
      rw [shape481670_data i hi])
  have hIHighSet : (I ∩ H).filter (Bare G x) = H.filter (Bare G x) := by
    ext y
    simp only [mem_filter,mem_inter]
    constructor
    · rintro ⟨⟨hyI,hyH⟩,hyB⟩
      exact ⟨hyH,hyB⟩
    · rintro ⟨hyH,hyB⟩
      exact ⟨⟨mem_filter.mpr ⟨mem_univ _,hyB⟩,hyH⟩,hyB⟩
  have hIHighContacts : bareContacts G (I ∩ H) x = 3 := by
    unfold bareContacts
    rw [hIHighSet]
    simpa [bareContacts] using hRootHigh
  have hBareRoot : bareContacts G I x = 9 := by
    unfold bareContacts
    have hFilter : I.filter (Bare G x) = I := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp hy).2
    rw [hFilter]
    exact hIcard
  have hOrdRoot : ordinaryContacts G I x = 9 := by
    unfold ordinaryContacts
    have hFilter : I.filter (G.Adj x) = I := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp hy).2.1
    rw [hFilter]
    exact hIcard
  have hLowCard : (I \ H).card = 6 := by
    have h := card_sdiff_add_card_inter I H
    change (I \ H).card + (I ∩ H).card = I.card at h
    rw [hIHighCard,hIcard] at h
    omega
  have hOrdLow : ordinaryContacts G (I \ H) x = 6 := by
    unfold ordinaryContacts
    have hFilter : (I \ H).filter (G.Adj x) = I \ H := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp (mem_sdiff.mp hy).1).2.1
    rw [hFilter,hLowCard]
  have hE : 1 ≤ bareHighExcess G H I := by
    have hNotI : x ∉ I := hxI
    have hOut : x ∈ H \ I := mem_sdiff.mpr ⟨hxH,hNotI⟩
    have hSingle := single_le_sum (s := H \ I)
      (f := fun y => bareContacts G (I ∩ H) y - 2)
      (fun _ _ => Nat.zero_le _) hOut
    change bareContacts G (I ∩ H) x - 2 ≤ bareHighExcess G H I at hSingle
    rw [hIHighContacts] at hSingle
    omega
  by_cases hLocal : OrdinaryLocal G I
  · have hFloor := (local_nine_or_ten_floors ctx hIind hLocal).1 hIcard
    have hRaw := raw_joint_root ctx hHigh hIind hRoot hFloor (by rw [hBareRoot])
    have hBonus : 14 ≤ gradeBonus G H I := by
      have hRaw' : 7 + bareHighExcess G H I + 6 ≤ gradeBonus G H I := by
        simpa [hIHighContacts] using hRaw
      omega
    let S := selectedLabels e I
    have hSumBonus : gradeBonus G H I =
        ∑ j ∈ S, (bareDegree G (e j) - 5) := shape481670_grade_bonus_labels hImage I
    have hCapAt (j : Fin 13) (hj : j ∈ S) :
        bareDegree G (e j) ≤ shape481670GradeCap j := by
      exact shape481670_label_grade_cap ctx hAlpha hImage hAdj j
    have hSupport : S = Finset.univ.filter (Shape481670.Adj i) := hLabels
    have hSupportCard : S.card = 3 := by rw [hSupport]; exact hShapeCard
    have hRawSum : (∑ j ∈ S, bareDegree G (e j)) = 29 := by
      have hDiffAdd : (∑ j ∈ S, (bareDegree G (e j) - 5)) + 5 * S.card =
          ∑ j ∈ S, bareDegree G (e j) := by
        calc
          _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) + (∑ _j ∈ S, (5 : ℕ)) := by simp [Nat.mul_comm]
          _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
          _ = _ := by
            apply sum_congr rfl
            intro j hj
            rw [Nat.sub_add_cancel (hHigh (e j) (by
              rw [← hImage]
              exact mem_map.mpr ⟨j,mem_univ _,rfl⟩))]
      have hLow : 29 ≤ ∑ j ∈ S, bareDegree G (e j) := by
        rw [← hSumBonus,hSupportCard] at hDiffAdd
        omega
      have hUpper : (∑ j ∈ S, bareDegree G (e j)) ≤
          ∑ j ∈ S, shape481670GradeCap j := sum_le_sum (s := S) hCapAt
      have hCapSum : (∑ j ∈ S, shape481670GradeCap j) = 29 := by
        rw [hSupport]
        exact shape481670_neighbor_cap_sum i hi
      omega
    have hGradeEq (j : Fin 13) (hj : j ∈ S) :
        bareDegree G (e j) = shape481670GradeCap j := by
      have hCapSum : (∑ k ∈ S, shape481670GradeCap k) = 29 := by
        rw [hSupport]
        exact shape481670_neighbor_cap_sum i hi
      by_contra hne
      have hlt : bareDegree G (e j) < shape481670GradeCap j := by
        have hle := hCapAt j hj
        omega
      have hOther := sum_le_sum (s := S.erase j) (fun k hk => hCapAt k (mem_of_mem_erase hk))
      have hBsum := sum_erase_add S (fun k => bareDegree G (e k)) hj
      have hCsum := sum_erase_add S (fun k => shape481670GradeCap k) hj
      rw [← hBsum] at hRawSum
      rw [← hCsum] at hCapSum
      omega
    have hPureTen (y : Fin 67) (hy10 : bareDegree G y = 10) : PureAt G y :=
      shape481670_grade_ten_pure hAlpha hy10
    have hPureAtLabel (j : Fin 13) (hj : j ∈ S) : PureAt G (e j) := by
      have hb := hGradeEq j hj
      by_cases hLowLabel : j.val < 10
      · have hb9 : bareDegree G (e j) = 9 := by simpa [shape481670GradeCap,hLowLabel] using hb
        have hHighContact := shape481670_labeled_contacts hImage hAdj j
        have hSmall := shape481670_low_degree j hLowLabel
        exact grade_nine_pure_of_at_most_three_high_bare_contacts ctx hAlpha hHigh hb9
          (by rw [hHighContact,hSmall])
      · have hb10 : bareDegree G (e j) = 10 := by simpa [shape481670GradeCap,hLowLabel] using hb
        exact hPureTen (e j) hb10
    let degreeScore := fun y : Fin 67 => G.degree y - purity G y
    have hScoreTerm (j : Fin 13) (hj : j ∈ S) :
        degreeScore (e j) = shape481670GradeCap j - 1 := by
      have hPure := hPureAtLabel j hj
      have hDegree := pure_vertex_degree_eq_bare_degree hPure
      have hPurity : purity G (e j) = 1 := by simp [purity,hPure]
      dsimp [degreeScore]
      rw [hDegree,hPurity,hGradeEq j hj]
    have hScoreSum : (∑ j ∈ S, degreeScore (e j)) = 26 := by
      have hAdd : (∑ j ∈ S, degreeScore (e j)) + S.card =
          ∑ j ∈ S, shape481670GradeCap j := by
        calc
          _ = (∑ j ∈ S, (shape481670GradeCap j - 1)) + (∑ _j ∈ S, (1 : ℕ)) := by
            rw [sum_congr rfl hScoreTerm]
            simp [Nat.mul_comm]
          _ = ∑ j ∈ S, (shape481670GradeCap j - 1 + 1) := by rw [sum_add_distrib]
          _ = _ := by
            apply sum_congr rfl
            intro j hj
            exact Nat.sub_add_cancel (by
              have := hCapAt j hj
              have hcap : 1 ≤ shape481670GradeCap j := by unfold shape481670GradeCap; split_ifs <;> omega
              exact hcap)
      have hCapSum : (∑ j ∈ S, shape481670GradeCap j) = 29 := by
        rw [hSupport]
        exact shape481670_neighbor_cap_sum i hi
      rw [hSupportCard,hCapSum] at hAdd
      omega
    have hDegreeLower : 27 ≤ ∑ j ∈ S, degreeScore (e j) := by
      have hD := rooted_weighted_scores (G := G) (H := H) (I := I) ctx hH hHigh hIind hLocal
        hRoot (f := 7) (rb := 9) (ro := 9) (q := 6) hFloor
        (by rw [hBareRoot]) (by rw [hOrdRoot])
        (by rw [hOrdLow]) 0 degreeScore (fun y => ordinaryContacts G (lows H) y)
        (by
          intro y hy
          have hd : purity G y ≤ G.degree y := by
            by_cases hPure : PureAt G y
            · have hdeg := pure_vertex_degree_eq_bare_degree hPure
              have hb := hHigh y (mem_inter.mp hy).2
              have hp : purity G y = 1 := by simp [purity,hPure]
              rw [hp,hdeg]
              omega
            · simp [purity,hPure]
          simp only [zero_mul]
          dsimp [degreeScore]
          simpa using (le_of_eq (Nat.sub_add_cancel hd).symm))
        (by intro y hy; simp)
      have hDdegree := hD.1
      simp only [zero_mul,zero_add] at hDdegree
      change 13 * (I ∩ H).card + 134 + bareHighExcess G H I +
        (9 - max 2 (bareContacts G (I ∩ H) x)) ≤
          (∑ y ∈ I ∩ H, degreeScore y) + 17 * I.card at hDdegree
      rw [hIHighCard,hIcard,hIHighContacts] at hDdegree
      have hActualScore : (∑ y ∈ I ∩ H, degreeScore y) = 26 := by
        rw [← selectedLabels_map (J := I) hImage, sum_map]
        simpa [S] using hScoreSum
      omega
    omega
  ·
    have hProbe := actual_bare_probe (H := H) (G := G) (x := x) ctx hAlpha (by
      simpa [x] using (by omega : 7 ≤ bareDegree G (e i)))
    rcases hProbe with ⟨J,u,hJ,hLocalJ,hChain,hxJ,hOrder,hSize,hBare,hCross,hWidth,_⟩
    have huCases : u = 0 ∨ u = 1 := by rw [hi9] at hSize; rcases hOrder with h9 | h10 <;> omega
    rcases huCases with rfl | rfl
    · cases hChain with
      | refl => exact hLocal hLocalJ
    · rcases hOrder with hOrder9 | hOrder10
      · rw [hi9] at hSize
        omega
      ·
        have hRootCross : 3 ≤ bareContacts G (J ∩ H) x + 1 := by
          rw [← hRootHigh]
          exact hCross
        have htLe : bareContacts G (J ∩ H) x ≤ 3 := by
          have hSub : (J ∩ H).filter (Bare G x) ⊆ H.filter (Bare G x) := by
            intro y hy
            exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).2,
              (mem_filter.mp hy).2⟩
          have := card_le_card hSub
          change bareContacts G (J ∩ H) x ≤ bareContacts G H x at this
          rw [hRootHigh] at this
          exact this
        have htLower : 2 ≤ bareContacts G (J ∩ H) x := by omega
        have hsBound : (J ∩ H).card ≤ 5 := by
          have := hWidth
          omega
        have hFloor : 5 * J.card + 13 ≤ effective G J :=
          (local_nine_or_ten_floors ctx hJ hLocalJ).2 hOrder10
        have hRootJ : x ∈ H \ J := mem_sdiff.mpr ⟨hxH,hxJ⟩
        have hJHigh : bareHighExcess G H J ≥ bareContacts G (J ∩ H) x - 2 := by
          have hs := single_le_sum (s := H \ J)
            (f := fun y => bareContacts G (J ∩ H) y - 2) (fun _ _ => Nat.zero_le _) hRootJ
          change bareContacts G (J ∩ H) x - 2 ≤ bareHighExcess G H J at hs
          exact hs
        have hRawJ := raw_joint_root ctx hHigh hJ hRootJ hFloor (f := 13) (r := 8) (by
          have hb := hBare
          omega)
        have hBonusJ : 19 ≤ gradeBonus G H J := by
          have hT : max 2 (bareContacts G (J ∩ H) x) = bareContacts G (J ∩ H) x :=
            max_eq_right htLower
          rw [hT] at hRawJ
          omega
        let S := selectedLabels e J
        have hSshape := labeled_selected_shape (F := Shape481670) hImage hAdj hJ
        have hSind : AtlasIndependentMask Shape481670 S := hSshape.1
        have hSCard : S.card = (J ∩ H).card :=
          shape481670_selected_labels_card (G := G) hImage J
        have hSupper : S.card ≤ 5 := by omega
        have hCap (j : Fin 13) (hj : j ∈ S) :
            bareDegree G (e j) ≤ shape481670GradeCap j :=
          shape481670_label_grade_cap ctx hAlpha hImage hAdj j
        have hGradeSum : 5 * S.card + 19 ≤
            ∑ j ∈ S, bareDegree G (e j) := by
          have hBonus := shape481670_grade_bonus_labels (G := G) hImage J
          have hBonusS : gradeBonus G H J =
              ∑ j ∈ S, (bareDegree G (e j) - 5) := by
            simpa [S] using hBonus
          have hLower : 5 * S.card + gradeBonus G H J ≤
              ∑ j ∈ S, bareDegree G (e j) := by
            have hEq : gradeBonus G H J + 5 * S.card =
                ∑ j ∈ S, bareDegree G (e j) := by
              rw [hBonusS]
              calc
                _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) +
                      (∑ _j ∈ S, (5 : ℕ)) := by simp [Nat.mul_comm]
                _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
                _ = ∑ j ∈ S, bareDegree G (e j) := by
                  apply sum_congr rfl
                  intro j hj
                  exact Nat.sub_add_cancel (hHigh (e j) (by
                    rw [← hImage]
                    exact mem_map.mpr ⟨j,mem_univ _,rfl⟩))
            omega
          omega
        have hCapSum : (∑ j ∈ S, bareDegree G (e j)) ≤
            ∑ j ∈ S, shape481670GradeCap j := sum_le_sum hCap
        have hSlarge : 4 ≤ S.card := by
          by_contra hlt
          have hs : S.card ≤ 3 := by omega
          have hEach : ∀ j ∈ S, bareDegree G (e j) ≤ 10 := by
            intro j hj
            have := hCap j hj
            unfold shape481670GradeCap at this
            split_ifs at this <;> omega
          have hSumUpper : (∑ j ∈ S, bareDegree G (e j)) ≤ 10 * S.card := by
            calc
              _ ≤ ∑ j ∈ S, 10 := sum_le_sum hEach
              _ = _ := by simp [Nat.mul_comm]
          omega
        have hS_cases : S.card = 4 ∨ S.card = 5 := by omega
        rcases hS_cases with hS4 | hS5
        · have hNoKL : ¬ ((⟨10, by decide⟩ : Fin 13) ∈ S ∧ (⟨11, by decide⟩ : Fin 13) ∈ S) := by
            intro hBoth
            exact hSind ⟨10,by decide⟩ hBoth.1 ⟨11,by decide⟩ hBoth.2 (by decide)
          have hCap38 := shape481670_four_support_cap S hS4 hNoKL
          have hSumUpper : (∑ j ∈ S, bareDegree G (e j)) ≤ 38 := hCapSum.trans hCap38
          omega
        · have ht3 : bareContacts G (J ∩ H) x = 3 := by omega
          have hWidth' := hWidth
          rw [ht3] at hWidth'
          have hCardS : S.card = 5 := hS5
          have hHighContactSet : (J ∩ H).filter (Bare G x) = H.filter (Bare G x) := by
            have hSub : (J ∩ H).filter (Bare G x) ⊆ H.filter (Bare G x) := by
              intro y hy
              exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).2,
                (mem_filter.mp hy).2⟩
            apply Finset.eq_of_subset_of_card_le hSub
            change bareContacts G H x ≤ bareContacts G (J ∩ H) x
            rw [ht3,hRootHigh]
          have hNeighbours : Finset.univ.filter (Shape481670.Adj i) ⊆ S := by
            intro j hj
            have hAdjij : Bare G x (e j) := by
              simpa [x] using (hAdj i j).mp (mem_filter.mp hj).2
            have hjH : e j ∈ H := by
              rw [← hImage]
              exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
            have hjJH : e j ∈ (J ∩ H).filter (Bare G x) := by
              rw [hHighContactSet]
              exact mem_filter.mpr ⟨hjH,hAdjij⟩
            have hjJ : e j ∈ J := (mem_inter.mp (mem_filter.mp hjJH).1).1
            change j ∈ selectedLabels e J
            simp [selectedLabels]
            exact hjJ
          have hNcard : (Finset.univ.filter (Shape481670.Adj i)).card = 3 :=
            shape481670_data i hi
          have hNsubset : shape481670Neighbors i ⊆ S := by
            rw [← shape481670_neighbor_set i hi]
            exact hNeighbours
          have hNeighborCard : (shape481670Neighbors i).card = 3 := by
            rw [← shape481670_neighbor_set i hi]
            exact shape481670_data i hi
          have hExtras : (S \ shape481670Neighbors i).card = 2 := by
            have hDiff := card_sdiff_of_subset hNsubset
            rw [hCardS,hNeighborCard] at hDiff
            omega
          have hExtraSubset : S \ shape481670Neighbors i ⊆
              Finset.univ.filter (fun j : Fin 13 => ¬ Shape481670.Adj i j ∧
                ∀ k : Fin 13, Shape481670.Adj i k → ¬ Shape481670.Adj j k) := by
            intro j hj
            have hjS := (mem_sdiff.mp hj).1
            have hjNotN := (mem_sdiff.mp hj).2
            have hjNotAdj : ¬ Shape481670.Adj i j := by
              intro hAdjij
              have : j ∈ shape481670Neighbors i := by
                rw [← shape481670_neighbor_set i hi]
                exact mem_filter.mpr ⟨mem_univ _,hAdjij⟩
              exact hjNotN this
            refine mem_filter.mpr ⟨mem_univ _,hjNotAdj,?_⟩
            intro k hik hAdjjk
            exact hSind j hjS k (hNeighbours (mem_filter.mpr ⟨mem_univ _,hik⟩)) hAdjjk
          have hCardEligible := (card_le_card hExtraSubset).trans (shape481670_extra_capacity i hi)
          omega

theorem shape481670_no_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, Shape481670.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hi10 : bareDegree G (e i) = 10) : False := by
  classical
  have hCap := shape481670_label_grade_cap ctx hAlpha hImage hAdj i
  by_cases hiLow : i.val < 10
  · have : bareDegree G (e i) ≤ 9 := by
      simpa [shape481670GradeCap,hiLow] using hCap
    omega
  · have hiHub : i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by omega
    let x := e i
    let I := bareRow G x
    have hxH : x ∈ H := by
      rw [← hImage]
      exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    have hInd : G.IsIndepSet I := bare_row_independent x
    have hIcard : I.card = 10 := (bare_row_card (G := G) x).trans hi10
    have hxI : x ∉ I := by
      intro hx
      exact (mem_filter.mp hx).2.1.ne rfl
    have hRoot : x ∈ H \ I := mem_sdiff.mpr ⟨hxH,hxI⟩
    have hLocal : OrdinaryLocal G I :=
      ordinary_local_of_maximum_independent hInd (hIcard.trans hAlpha.symm)
    have hFloor := (local_nine_or_ten_floors ctx hInd hLocal).2 hIcard
    have hRootContacts : bareContacts G I x = 10 := by
      unfold bareContacts
      have hFilter : I.filter (Bare G x) = I := by
        apply filter_eq_self.mpr
        intro y hy
        exact (mem_filter.mp hy).2
      rw [hFilter,hIcard]
    have hShapeContacts := shape481670_labeled_contacts hImage hAdj i
    have hIHighSet : (I ∩ H).filter (Bare G x) = H.filter (Bare G x) := by
      ext y
      simp only [mem_filter,mem_inter]
      constructor
      · rintro ⟨⟨hyI,hyH⟩,hyB⟩
        exact ⟨hyH,hyB⟩
      · rintro ⟨hyH,hyB⟩
        exact ⟨⟨mem_filter.mpr ⟨mem_univ _,hyB⟩,hyH⟩,hyB⟩
    have hHighContacts : bareContacts G (I ∩ H) x =
        (Finset.univ.filter (Shape481670.Adj i)).card := by
      unfold bareContacts
      rw [hIHighSet]
      simpa [bareContacts,x] using hShapeContacts
    have hTlow : 5 ≤ bareContacts G (I ∩ H) x := by
      rw [hHighContacts]
      fin_cases i <;> norm_num at hiHub <;> decide
    have hE : bareContacts G (I ∩ H) x - 2 ≤ bareHighExcess G H I := by
      have hs := single_le_sum (s := H \ I)
        (f := fun y => bareContacts G (I ∩ H) y - 2) (fun _ _ => Nat.zero_le _) hRoot
      change bareContacts G (I ∩ H) x - 2 ≤ bareHighExcess G H I at hs
      exact hs
    have hRaw := raw_joint_root ctx hHigh hInd hRoot hFloor (f := 13) (r := 10)
      (by rw [hRootContacts])
    have hTmax : max 2 (bareContacts G (I ∩ H) x) = bareContacts G (I ∩ H) x :=
      max_eq_right (by omega)
    have hBonusLower : 21 ≤ gradeBonus G H I := by
      rw [hTmax] at hRaw
      omega
    let S := selectedLabels e I
    have hSupport : S = Finset.univ.filter (Shape481670.Adj i) :=
      shape481670_selected_labels_row hAdj i
    have hCardS : S.card = (Finset.univ.filter (Shape481670.Adj i)).card := by rw [hSupport]
    have hBonus := shape481670_grade_bonus_labels (G := G) hImage I
    have hBonusS : gradeBonus G H I =
        ∑ j ∈ S, (bareDegree G (e j) - 5) := by simpa [S] using hBonus
    have hGradeSum : 5 * S.card + 21 ≤ ∑ j ∈ S, bareDegree G (e j) := by
      have hEq : gradeBonus G H I + 5 * S.card =
          ∑ j ∈ S, bareDegree G (e j) := by
        rw [hBonusS]
        calc
          _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) +
                (∑ _j ∈ S, (5 : ℕ)) := by simp [Nat.mul_comm]
          _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
          _ = ∑ j ∈ S, bareDegree G (e j) := by
            apply sum_congr rfl
            intro j hj
            exact Nat.sub_add_cancel (hHigh (e j) (by
              rw [← hImage]
              exact mem_map.mpr ⟨j,mem_univ _,rfl⟩))
      omega
    have hCapAdj (j : Fin 13) (hj : j ∈ S) :
        bareDegree G (e j) ≤ shape481670AdjustedCap j := by
      by_cases hjLow : j.val < 4
      · have hCapj := shape481670_label_grade_cap ctx hAlpha hImage hAdj j
        have hNot9 : bareDegree G (e j) ≠ 9 := by
          intro h9
          exact shape481670_no_grade_nine_low_center ctx hH hAlpha hHigh hImage hAdj j hjLow h9
        unfold shape481670AdjustedCap
        simp [hjLow]
        have hLe9 : bareDegree G (e j) ≤ 9 := by
          simpa [shape481670GradeCap,show j.val < 10 by omega] using hCapj
        omega
      · have hCapj := shape481670_label_grade_cap ctx hAlpha hImage hAdj j
        simpa [shape481670AdjustedCap,hjLow] using hCapj
    have hCapSum : (∑ j ∈ S, bareDegree G (e j)) ≤
        ∑ j ∈ S, shape481670AdjustedCap j := sum_le_sum hCapAdj
    have hCapSumExact : (∑ j ∈ S, shape481670AdjustedCap j) =
        if i.val = 12 then 50 else 44 := by
      rw [hSupport]
      exact shape481670_hub_adjusted_cap_sum i hiHub
    have hSSize : S.card = 5 ∨ S.card = 6 := by
      rw [hCardS]
      fin_cases i <;> norm_num at hiHub <;> decide
    rcases hSSize with hS5 | hS6
    · have : 46 ≤ 44 := by
        have h := hGradeSum.trans hCapSum
        have hiNot12 : i.val ≠ 12 := by
          intro hi12
          have hN : (Finset.univ.filter (Shape481670.Adj i)).card = 6 := by
            have hiEq : i = (⟨12,by decide⟩ : Fin 13) := Fin.ext hi12
            subst i
            decide
          rw [hCardS,hN] at hS5
          omega
        rw [hS5] at h
        rw [if_neg hiNot12] at hCapSumExact
        rw [hCapSumExact] at h
        omega
      omega

    · have : 51 ≤ 50 := by
        have h := hGradeSum.trans hCapSum
        have hi12 : i.val = 12 := by
          rcases hiHub with hi10 | hi11 | hi12
          · have hCard : (Finset.univ.filter (Shape481670.Adj i)).card = 5 := by
              have hiEq : i = (⟨10,by decide⟩ : Fin 13) := Fin.ext hi10
              subst i
              decide
            rw [hCardS,hCard] at hS6
            omega
          · have hCard : (Finset.univ.filter (Shape481670.Adj i)).card = 5 := by
              have hiEq : i = (⟨11,by decide⟩ : Fin 13) := Fin.ext hi11
              subst i
              decide
            rw [hCardS,hCard] at hS6
            omega
          · exact hi12
        rw [hS6] at h
        rw [if_pos hi12] at hCapSumExact
        rw [hCapSumExact] at h
        omega
      omega

theorem shape481670_no_grade_ten_in_H
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : Finset.univ.map e = H)
    (hAdj : ∀ i j, Shape481670.Adj i j ↔ Bare G (e i) (e j)) :
    ∀ x ∈ H, bareDegree G x ≠ 10 := by
  intro x hx hx10
  rw [← hImage] at hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  exact shape481670_no_grade_ten ctx hH hAlpha hHigh hImage hAdj i hx10
open Classical in
private theorem shape481670_bare_degree_le_degree
    {G : SimpleGraph (Fin 67)} (y : Fin 67) : bareDegree G y ≤ G.degree y := by
  classical
  have hSub : (Finset.univ.filter (Bare G y)) ⊆ G.neighborFinset y := by
    intro z hz
    exact (G.mem_neighborFinset y z).mpr (mem_filter.mp hz).2.1
  have h := card_le_card hSub
  change bareDegree G y ≤ (G.neighborFinset y).card at h
  rw [G.card_neighborFinset_eq_degree] at h
  exact h

#print axioms shape481670_no_grade_nine_low_center
#print axioms shape481670_no_grade_ten
#print axioms shape481670_no_grade_ten_in_H

end Erdos151.Order67.RankTenJoint
