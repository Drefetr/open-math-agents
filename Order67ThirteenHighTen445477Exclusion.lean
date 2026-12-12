import Order67ThirteenHighTen445477Finish
import Order67ThirteenHighTenJointWeights
import Order67ThirteenHighTenJointHighGrade
import Order67ThirteenHighTenGradeEightPureFromThirdRowLuna

/-! Finish the 445363 and 477713 grade-ten hub branches from the exact
support certificates. -/

namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_card bare_row_independent)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open RankTenLowDegreeLuna (pure_low_contacts_eq_spokes)
open RankTenJoint (purity)
open ElevenHighThirteen (spokes)
open scoped Classical

private theorem hub_grade_nine_spoke
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCap : ∀ j, bareDegree G (e j) ≤ atlasCap445477 j)
    (hHubRow : (highNeighbors F (⟨12, by decide⟩ : Fin 13)).card = 6)
    (hHubLow : ∀ j ∈ highNeighbors F (⟨12, by decide⟩ : Fin 13), j.val < 6)
    (hubGrade : bareDegree G (e ⟨12, by decide⟩) = 10) :
    ∃ i : Fin 13, i.val < 6 ∧ bareDegree G (e i) = 9 := by
  let v : Fin 13 := ⟨12, by decide⟩
  let x := e v
  let I := bareRow G x
  have hxH : x ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨v, mem_univ _, rfl⟩
  have hInd : G.IsIndepSet I := bare_row_independent x
  have hIcard : I.card = 10 := (bare_row_card (G := G) x).trans hubGrade
  have hxI : x ∉ I := by
    intro hx
    exact (mem_filter.mp hx).2.1.ne rfl
  have hRoot : x ∈ H \ I := mem_sdiff.mpr ⟨hxH, hxI⟩
  have hLocal : OrdinaryLocal G I :=
    ordinary_local_of_maximum_independent hInd (hIcard.trans hAlpha.symm)
  have hFloor := (local_nine_or_ten_floors ctx hInd hLocal).2 hIcard
  have hBareRoot : bareContacts G I x = 10 := by
    unfold bareContacts
    have hf : I.filter (Bare G x) = I := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp hy).2
    rw [hf, hIcard]
  have hT : bareContacts G (I ∩ H) x = 6 := by
    have hEq : bareContacts G H x = 6 := by
      have h := labeled_contacts (G := G) (e := e) hAdj univ v
      rw [hImage] at h
      have hRow : (univ.filter (F.Adj v)).card = 6 := by
        simpa [highNeighbors, v] using hHubRow
      exact h.symm.trans hRow
    have hSet : (I ∩ H).filter (Bare G x) = H.filter (Bare G x) := by
      ext y
      simp only [mem_filter, mem_inter]
      constructor
      · rintro ⟨⟨_, hyH⟩, hyBare⟩
        exact ⟨hyH, hyBare⟩
      · rintro ⟨hyH, hyBare⟩
        exact ⟨⟨mem_filter.mpr ⟨mem_univ _, hyBare⟩, hyH⟩, hyBare⟩
    unfold bareContacts
    rw [hSet]
    exact hEq
  have hEx : 4 ≤ bareHighExcess G H I := by
    have hs := single_le_sum (s := H \ I)
      (f := fun y => bareContacts G (I ∩ H) y - 2)
      (fun _ _ => Nat.zero_le _) hRoot
    change bareContacts G (I ∩ H) x - 2 ≤ bareHighExcess G H I at hs
    rw [hT] at hs
    exact hs
  have hRaw := raw_joint_root ctx hHigh hInd hRoot hFloor (f := 13) (r := 10) (by
    rw [hBareRoot])
  rw [show max 2 (bareContacts G (I ∩ H) x) = 6 by rw [hT]; omega] at hRaw
  have hBonus : 21 ≤ gradeBonus G H I := by omega
  let S := selectedLabels e I
  have hS : S = highNeighbors F v := by
    ext j
    simp only [S, selectedLabels, highNeighbors, mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      have hBare : Bare G (e v) (e j) := (mem_filter.mp hj).2
      exact (hAdj v j).mpr hBare
    · intro hj
      have hBare := (hAdj v j).mp hj
      exact mem_filter.mpr ⟨mem_univ _, hBare⟩
  have hScard : S.card = 6 := by rw [hS, hHubRow]
  have hBonusLabels : gradeBonus G H I = ∑ j ∈ S, (bareDegree G (e j) - 5) := by
    unfold gradeBonus
    rw [← selectedLabels_map (J := I) hImage, sum_map]
  have hDegreeEq : gradeBonus G H I + 5 * S.card =
      ∑ j ∈ S, bareDegree G (e j) := by
    rw [hBonusLabels]
    calc
      _ = (∑ j ∈ S, (bareDegree G (e j) - 5)) + ∑ _j ∈ S, (5 : ℕ) := by
        simp [Nat.mul_comm]
      _ = ∑ j ∈ S, (bareDegree G (e j) - 5 + 5) := by rw [sum_add_distrib]
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        exact Nat.sub_add_cancel (hHigh (e j) (by
          rw [← hImage]
          exact mem_map.mpr ⟨j, mem_univ _, rfl⟩))
  have hDegreeLower : 51 ≤ ∑ j ∈ S, bareDegree G (e j) := by
    rw [hScard] at hDegreeEq
    omega
  by_contra hNo
  have hNo9 : ∀ j ∈ S, bareDegree G (e j) ≠ 9 := by
    intro j hj h9
    have hjSpoke : j ∈ highNeighbors F v := by rw [← hS]; exact hj
    have hjSmall := hHubLow j hjSpoke
    exact hNo ⟨j, hjSmall, h9⟩
  have hDegreeUpper : (∑ j ∈ S, bareDegree G (e j)) ≤ 8 * S.card := by
    calc
      (∑ j ∈ S, bareDegree G (e j)) ≤ ∑ j ∈ S, (8 : ℕ) := by
        apply sum_le_sum
        intro j hj
        have hjSpoke : j ∈ highNeighbors F v := by rw [← hS]; exact hj
        have hjSmall := hHubLow j hjSpoke
        have hCapj : atlasCap445477 j = 9 := by
          simp [atlasCap445477, show j.val ≠ 12 by omega]
        have hle := hCap j
        rw [hCapj] at hle
        have hne := hNo9 j hj
        omega
      _ = 8 * S.card := by simp [Nat.mul_comm]
  have := hDegreeLower.trans hDegreeUpper
  rw [hScard] at this
  omega

private theorem hub_row445 :
    (highNeighbors Shape445363 (⟨12, by decide⟩ : Fin 13)).card = 6 := by decide

private theorem hub_low445 :
    ∀ j ∈ highNeighbors Shape445363 (⟨12, by decide⟩ : Fin 13), j.val < 6 := by
  decide +revert

private theorem hub_row477 :
    (highNeighbors Shape477713 (⟨12, by decide⟩ : Fin 13)).card = 6 := by decide

private theorem hub_low477 :
    ∀ j ∈ highNeighbors Shape477713 (⟨12, by decide⟩ : Fin 13), j.val < 6 := by
  decide +revert

private theorem all_spoke_grades445
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j))
    (hubGrade : bareDegree G (e ⟨12, by decide⟩) = 10) :
    ∀ j : Fin 13, j.val < 6 → bareDegree G (e j) = 9 := by
  have hCap := cap445 ctx hAlpha hImage hAdj
  obtain ⟨i, hi, hi9⟩ := hub_grade_nine_spoke ctx hAlpha hHigh hImage hAdj hCap
    hub_row445 hub_low445 hubGrade
  have hiH : e i ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  obtain ⟨J, hJ, hLocal, hJcard, hiJ, hSupport, hCaps⟩ :=
    grade_nine_shape445_original_support ctx hH hAlpha hHigh hImage hAdj i hi hiH hi9
  have h10all : ∀ k : Fin 13, k.val < 6 →
      (⟨10, by decide⟩ : Fin 13) ∈ targetSupport445 k := by decide +revert
  have h11all : ∀ k : Fin 13, k.val < 6 →
      (⟨11, by decide⟩ : Fin 13) ∈ targetSupport445 k := by decide +revert
  have h10mem : (⟨10, by decide⟩ : Fin 13) ∈ targetSupport445 i := by
    exact h10all i hi
  have h11mem : (⟨11, by decide⟩ : Fin 13) ∈ targetSupport445 i := by
    exact h11all i hi
  have h10Grade : bareDegree G (e ⟨10, by decide⟩) = 9 := by
    have hc := hCaps ⟨10, by decide⟩ h10mem
    simpa [atlasCap445477] using hc
  have h11Grade : bareDegree G (e ⟨11, by decide⟩) = 9 := by
    have hc := hCaps ⟨11, by decide⟩ h11mem
    simpa [atlasCap445477] using hc
  have h10H : e ⟨10, by decide⟩ ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨_, mem_univ _, rfl⟩
  have h11H : e ⟨11, by decide⟩ ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨_, mem_univ _, rfl⟩
  obtain ⟨JK, hJK, hKLocal, hKcard, hKnot, hKSupport, hKCaps⟩ :=
    grade_nine_shape445_K_reverse_support ctx hH hAlpha hHigh hImage hAdj h10H h10Grade
  obtain ⟨JL, hJL, hLLocal, hLcard, hLnot, hLSupport, hLCaps⟩ :=
    grade_nine_shape445_L_reverse_support ctx hH hAlpha hHigh hImage hAdj h11H h11Grade
  intro j hj
  have hMemAll : ∀ k : Fin 13, k.val < 6 →
      k ∈ reverseSupport445K ∨ k ∈ reverseSupport445L := by decide +revert
  have hMem := hMemAll j hj
  rcases hMem with hk | hl
  · have hc := hKCaps j hk
    simpa [atlasCap445477, show j.val ≠ 12 by omega] using hc
  · have hc := hLCaps j hl
    simpa [atlasCap445477, show j.val ≠ 12 by omega] using hc

private theorem all_spoke_grades477
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j))
    (hubGrade : bareDegree G (e ⟨12, by decide⟩) = 10) :
    ∀ j : Fin 13, j.val < 6 → bareDegree G (e j) = 9 := by
  have hCap := cap477 ctx hAlpha hImage hAdj
  obtain ⟨i, hi, hi9⟩ := hub_grade_nine_spoke ctx hAlpha hHigh hImage hAdj hCap
    hub_row477 hub_low477 hubGrade
  have hiH : e i ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  obtain ⟨J, hJ, hLocal, hJcard, hiJ, hSupport, hCaps⟩ :=
    grade_nine_shape477_original_support ctx hH hAlpha hHigh hImage hAdj i hi hiH hi9
  have h8all : ∀ k : Fin 13, k.val < 6 →
      (⟨8, by decide⟩ : Fin 13) ∈ targetSupport477 k := by decide +revert
  have h9all : ∀ k : Fin 13, k.val < 6 →
      (⟨9, by decide⟩ : Fin 13) ∈ targetSupport477 k := by decide +revert
  have h8mem : (⟨8, by decide⟩ : Fin 13) ∈ targetSupport477 i := by
    exact h8all i hi
  have h9mem : (⟨9, by decide⟩ : Fin 13) ∈ targetSupport477 i := by
    exact h9all i hi
  have h8Grade : bareDegree G (e ⟨8, by decide⟩) = 9 := by
    have hc := hCaps ⟨8, by decide⟩ h8mem
    simpa [atlasCap445477] using hc
  have h9Grade : bareDegree G (e ⟨9, by decide⟩) = 9 := by
    have hc := hCaps ⟨9, by decide⟩ h9mem
    simpa [atlasCap445477] using hc
  have h8H : e ⟨8, by decide⟩ ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨_, mem_univ _, rfl⟩
  have h9H : e ⟨9, by decide⟩ ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨_, mem_univ _, rfl⟩
  obtain ⟨JI, hJI, hILocal, hIcard, hInot, hISupport, hICaps⟩ :=
    grade_nine_shape477_I_reverse_support ctx hH hAlpha hHigh hImage hAdj h8H h8Grade
  obtain ⟨JJ, hJJ, hJLocal, hJcard, hJnot, hJSupport, hJCaps⟩ :=
    grade_nine_shape477_J_reverse_support ctx hH hAlpha hHigh hImage hAdj h9H h9Grade
  intro j hj
  have hMemAll : ∀ k : Fin 13, k.val < 6 →
      k ∈ reverseSupport477I ∨ k ∈ reverseSupport477J := by decide +revert
  have hMem := hMemAll j hj
  rcases hMem with hi' | hj'
  · have hc := hICaps j hi'
    simpa [atlasCap445477, show j.val ≠ 12 by omega] using hc
  · have hc := hJCaps j hj'
    simpa [atlasCap445477, show j.val ≠ 12 by omega] using hc

private theorem bare_degree_split (G : SimpleGraph (Fin 67))
    (H : Finset (Fin 67)) (x : Fin 67) :
    bareDegree G x = spokes G H x + bareContacts G H x := by
  simpa [spokes, lows, bareDegree, bareContacts] using
    (Erdos151.Order67.bareContacts_partition (G := G) (I := univ) (H := H) x).symm

private theorem atlas_spoke_pure_and_low_contacts
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hSpokeRow : ∀ j : Fin 13, j.val < 6 → (highNeighbors F j).card = 3)
    (j : Fin 13) (hj : j.val < 6) (hGrade : bareDegree G (e j) = 9) :
    PureAt G (e j) ∧ ordinaryContacts G (lows H) (e j) = 6 := by
  have hHj : e j ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hContacts : bareContacts G H (e j) = 3 := by
    have h := labeled_contacts (G := G) (e := e) hAdj univ j
    rw [hImage] at h
    have hr := hSpokeRow j hj
    simpa [highNeighbors] using h.symm.trans hr
  have hPure := grade_nine_pure_of_at_most_three_high_bare_contacts
    ctx hAlpha hHigh hGrade (by rw [hContacts])
  have hLowBare : spokes G H (e j) = 6 := by
    have h := bare_degree_split G H (e j)
    rw [hGrade, hContacts] at h
    omega
  have hLowOrd := pure_low_contacts_eq_spokes (G := G) (H := H) hPure
  rw [hLowOrd, hLowBare]
  exact ⟨hPure, rfl⟩

private theorem hub_score_impossible
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj]
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hHubRow : (highNeighbors F (⟨12, by decide⟩ : Fin 13)).card = 6)
    (hHubLow : ∀ j ∈ highNeighbors F (⟨12, by decide⟩ : Fin 13), j.val < 6)
    (hSpokeRow : ∀ j : Fin 13, j.val < 6 → (highNeighbors F j).card = 3)
    (hSpokeGrade : ∀ j : Fin 13, j.val < 6 → bareDegree G (e j) = 9)
    (hubGrade : bareDegree G (e ⟨12, by decide⟩) = 10) : False := by
  let v : Fin 13 := ⟨12, by decide⟩
  let x := e v
  let I := bareRow G x
  let S := selectedLabels e I
  let degreeScore := fun y : Fin 67 => G.degree y - purity G y
  let lowScore := fun y : Fin 67 => ordinaryContacts G (lows H) y - purity G y
  have hxH : x ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨v, mem_univ _, rfl⟩
  have hInd : G.IsIndepSet I := bare_row_independent x
  have hIcard : I.card = 10 := (bare_row_card (G := G) x).trans hubGrade
  have hxI : x ∉ I := by
    intro hx
    exact (mem_filter.mp hx).2.1.ne rfl
  have hRoot : x ∈ H \ I := mem_sdiff.mpr ⟨hxH, hxI⟩
  have hLocal : OrdinaryLocal G I :=
    ordinary_local_of_maximum_independent hInd (hIcard.trans hAlpha.symm)
  have hFloor := (local_nine_or_ten_floors ctx hInd hLocal).2 hIcard
  have hS : S = highNeighbors F v := by
    ext j
    simp only [S, I, selectedLabels, ManyHigh.bareRow, highNeighbors,
      mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      have hBare : Bare G (e v) (e j) := hj
      exact (hAdj v j).mpr hBare
    · intro hj
      exact (hAdj v j).mp hj
  have hScard : S.card = 6 := by rw [hS, hHubRow]
  have hIHighCard : (I ∩ H).card = 6 := by
    calc
      (I ∩ H).card = (S.map e).card := by rw [selectedLabels_map (J := I) hImage]
      _ = S.card := by simp
      _ = 6 := hScard
  have hT : bareContacts G (I ∩ H) x = 6 := by
    have hFilter : (I ∩ H).filter (Bare G x) = I ∩ H := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp (mem_inter.mp hy).1).2
    unfold bareContacts
    rw [hFilter, hIHighCard]
  have hBareRoot : bareContacts G I x = 10 := by
    unfold bareContacts
    have hf : I.filter (Bare G x) = I := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp hy).2
    rw [hf, hIcard]
  have hOrdRoot : ordinaryContacts G I x = 10 := by
    unfold ordinaryContacts
    have hf : I.filter (G.Adj x) = I := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp hy).2.1
    rw [hf, hIcard]
  have hLowCard : (I \ H).card = 4 := by
    have hc := card_sdiff_add_card_inter I H
    change (I \ H).card + (I ∩ H).card = I.card at hc
    rw [hIHighCard, hIcard] at hc
    omega
  have hq : ordinaryContacts G (I \ H) x = 4 := by
    unfold ordinaryContacts
    have hf : (I \ H).filter (G.Adj x) = I \ H := by
      apply filter_eq_self.mpr
      intro y hy
      exact (mem_filter.mp ((mem_sdiff.mp hy).1)).2.1
    rw [hf, hLowCard]
  have hAllScore (y : Fin 67) (hy : y ∈ I ∩ H) :
      (∃ j : Fin 13, j ∈ S ∧ e j = y) := by
    rw [← selectedLabels_map (J := I) hImage] at hy
    exact mem_map.mp hy
  have hDegreeScore (y : Fin 67) (hy : y ∈ I ∩ H) :
      0 * (bareDegree G y - 5) + G.degree y ≤ degreeScore y + purity G y := by
    obtain ⟨j, hj, rfl⟩ := hAllScore y hy
    have hjSmall := hHubLow j (by rw [← hS]; exact hj)
    have hp := (atlas_spoke_pure_and_low_contacts ctx hAlpha hHigh hImage hAdj
      hSpokeRow j hjSmall (hSpokeGrade j hjSmall)).1
    have hpur : purity G (e j) ≤ G.degree (e j) := by
      have hdeg := pure_vertex_degree_eq_bare_degree hp
      rw [hdeg, hSpokeGrade j hjSmall]
      simp [purity, hp]
    dsimp [degreeScore]
    simp only [zero_mul, zero_add]
    exact le_of_eq (Nat.sub_add_cancel hpur).symm
  have hLowScore (y : Fin 67) (hy : y ∈ I ∩ H) :
      0 * (bareDegree G y - 5) + ordinaryContacts G (lows H) y ≤ lowScore y + purity G y := by
    obtain ⟨j, hj, rfl⟩ := hAllScore y hy
    have hjSmall := hHubLow j (by rw [← hS]; exact hj)
    have hp := (atlas_spoke_pure_and_low_contacts ctx hAlpha hHigh hImage hAdj
      hSpokeRow j hjSmall (hSpokeGrade j hjSmall)).1
    have hLow := (atlas_spoke_pure_and_low_contacts ctx hAlpha hHigh hImage hAdj
      hSpokeRow j hjSmall (hSpokeGrade j hjSmall)).2
    have hpur : purity G (e j) ≤ ordinaryContacts G (lows H) (e j) := by
      simp [purity, hp, hLow]
    dsimp [lowScore]
    simp only [zero_mul, zero_add]
    exact le_of_eq (Nat.sub_add_cancel hpur).symm
  have hBounds := rooted_weighted_scores (G := G) (H := H) (I := I)
    ctx hH hHigh hInd hLocal hRoot (f := 13) (rb := 10) (ro := 10) (q := 4)
    hFloor (by rw [hBareRoot]) (by rw [hOrdRoot]) (by rw [hq])
    0 degreeScore lowScore hDegreeScore hLowScore
  have hNeed := hBounds.2
  simp only [zero_mul, zero_add] at hNeed
  change 15 * (I ∩ H).card + 108 + 4 ≤
    (∑ y ∈ I ∩ H, lowScore y) + 17 * I.card at hNeed
  rw [hIHighCard, hIcard] at hNeed
  have hEach (j : Fin 13) (hj : j ∈ S) : lowScore (e j) = 5 := by
    have hjSmall := hHubLow j (by rw [← hS]; exact hj)
    have hSpoke := atlas_spoke_pure_and_low_contacts ctx hAlpha hHigh hImage hAdj
      hSpokeRow j hjSmall (hSpokeGrade j hjSmall)
    simp [lowScore, hSpoke.2, purity, hSpoke.1]
  have hScoreSum : (∑ y ∈ I ∩ H, lowScore y) = 30 := by
    rw [← selectedLabels_map (J := I) hImage, sum_map]
    calc
      (∑ j ∈ S, lowScore (e j)) = ∑ _j ∈ S, (5 : ℕ) := by
        apply sum_congr rfl
        intro j hj
        exact hEach j hj
      _ = 30 := by rw [sum_const, hScard]; norm_num [Nat.mul_comm]
  rw [hScoreSum] at hNeed
  omega

private theorem spoke_rows445 :
    ∀ j : Fin 13, j.val < 6 → (highNeighbors Shape445363 j).card = 3 := by
  decide +revert

private theorem spoke_rows477 :
    ∀ j : Fin 13, j.val < 6 → (highNeighbors Shape477713 j).card = 3 := by
  decide +revert

theorem shape445_no_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j))
    (hubGrade : bareDegree G (e ⟨12, by decide⟩) = 10) : False := by
  have hSpokes := all_spoke_grades445 ctx hH hAlpha hHigh hImage hAdj hubGrade
  exact hub_score_impossible ctx hH hAlpha hHigh hImage hAdj hub_row445 hub_low445
    spoke_rows445 hSpokes hubGrade

theorem shape477_no_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j))
    (hubGrade : bareDegree G (e ⟨12, by decide⟩) = 10) : False := by
  have hSpokes := all_spoke_grades477 ctx hH hAlpha hHigh hImage hAdj hubGrade
  exact hub_score_impossible ctx hH hAlpha hHigh hImage hAdj hub_row477 hub_low477
    spoke_rows477 hSpokes hubGrade

theorem shape445_no_grade_ten_in_H
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j)) :
    ∀ x ∈ H, bareDegree G x ≠ 10 := by
  intro x hx hx10
  rw [← hImage] at hx
  obtain ⟨i, -, rfl⟩ := mem_map.mp hx
  have hi12 := shape445_grade_ten_only_at_label12 ctx hAlpha hImage hAdj i hx10
  have hiEq : i = (⟨12, by decide⟩ : Fin 13) := Fin.ext hi12
  subst i
  exact shape445_no_grade_ten ctx hH hAlpha hHigh hImage hAdj hx10

theorem shape477_no_grade_ten_in_H
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j)) :
    ∀ x ∈ H, bareDegree G x ≠ 10 := by
  intro x hx hx10
  rw [← hImage] at hx
  obtain ⟨i, -, rfl⟩ := mem_map.mp hx
  have hi12 := shape477_grade_ten_only_at_label12 ctx hAlpha hImage hAdj i hx10
  have hiEq : i = (⟨12, by decide⟩ : Fin 13) := Fin.ext hi12
  subst i
  exact shape477_no_grade_ten ctx hH hAlpha hHigh hImage hAdj hx10

#print axioms hub_grade_nine_spoke
#print axioms all_spoke_grades445
#print axioms all_spoke_grades477
#print axioms hub_score_impossible
#print axioms shape445_no_grade_ten
#print axioms shape477_no_grade_ten
#print axioms shape445_no_grade_ten_in_H
#print axioms shape477_no_grade_ten_in_H

end Erdos151.Order67.RankTenJoint
