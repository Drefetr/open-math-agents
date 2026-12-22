import Order67ThirteenHighTenGradeEightFourLowExtraLuna
import Order67ThirteenHighTenSevenContactsImpossible

/-! Actual grade-eight purity from the third row and the ten-contact cap. -/

namespace Erdos151.Order67.RankTenLowDegreeLuna

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open RankTenJoint (purity gradeBonus lowCost spokeDeficit ordinaryCost)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem actual_third_row_pointwise
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLo : ∀ y ∈ H, 6 ≤ bareDegree G y) (hHi : ∀ y ∈ H, bareDegree G y ≤ 8)
    {z : Fin 67} (hz : z ∈ H) :
    3 * bareDegree G z + ordinaryContacts G (lows H) z ≤ 29 + purity G z := by
  have hInit := actual_initial_profile ctx hH hAlpha hLo hHi z hz
  have h86 (y : Fin 67) (hy : y ∈ H) (hb : bareDegree G y = 8) : spokes G H y ≤ 5 :=
    grade_eight_spokes_le_five_of_actual_caps ctx hH hAlpha hLo hHi hy hb
  have h8 (y : Fin 67) (hy : y ∈ H) (hb : bareDegree G y = 8) : G.degree y ≤ 10 := by
    have hAll := actual_initial_profile ctx hH hAlpha hLo hHi
    exact grade_eight_ordinary_degree_le_ten ctx hH hAlpha
      (fun w hw => (by omega : 5 ≤ 6).trans (hLo w hw)) hAll hy hb
  have h84 (y : Fin 67) (hy : y ∈ H) (hb : bareDegree G y = 8)
      (hc : spokes G H y = 4) : ordinaryContacts G (lows H) y ≤ 4 := by
    have heq := grade_eight_four_low_contacts_eq_four ctx hH hAlpha ctx.lowGrade
      (fun w hw => ⟨hLo w hw, hHi w hw⟩) h86 hy hb hc
    omega
  have h7 (y : Fin 67) (hy : y ∈ H) (hb : bareDegree G y = 7) : G.degree y ≤ 12 :=
    grade_seven_ordinary_degree_le_twelve ctx hH hAlpha hLo hHi hy hb
  exact third_row hInit (h86 z hz) (h8 z hz) (h84 z hz) (h7 z hz)

theorem pure_low_contacts_eq_spokes
    {u : Fin 67} (hPure : PureAt G u) :
    ordinaryContacts G (lows H) u = spokes G H u := by
  unfold ordinaryContacts ElevenHighThirteen.spokes bareContacts
  congr 1
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy, hadj⟩
    exact ⟨hy, hPure y hadj⟩
  · rintro ⟨hy, hBare⟩
    exact ⟨hy, hBare.1⟩

/-- Every grade-eight high is pure. A nonbare neighbor yields a nine retaining all
eight bare contacts. Locality contradicts the third row; nonlocality enlarges it
to a ten retaining at least seven, contradicting the checked ten-contact cap. -/
theorem actual_grade_eight_pure
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLo : ∀ y ∈ H, 6 ≤ bareDegree G y) (hHi : ∀ y ∈ H, bareDegree G y ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 8) : 1 ≤ purity G u := by
  have hPure : PureAt G u := by
    intro x hxAdj
    by_contra hNonbare
    let A : Finset (Fin 67) := univ.filter (Bare G u)
    let J : Finset (Fin 67) := insert x A
    have hAcard : A.card = 8 := by simpa [A, bareDegree] using hb
    have hxA : x ∉ A := fun hm => hNonbare (mem_filter.mp hm).2
    have hAind : G.IsIndepSet A := by simpa [A] using bareNeighbors_independent G univ u
    have hMiss (a : Fin 67) (ha : a ∈ A) : ¬ G.Adj x a := by
      intro hxa
      exact (mem_filter.mp ha).2.2 ⟨x, hxAdj.symm, hxa⟩
    have hJind : G.IsIndepSet J := by
      simpa [J] using indep_insert_of_misses hAind hMiss
    have hJcard : J.card = 9 := by simp [J, hxA, hAcard]
    have huJ : u ∈ H \ J := by
      apply mem_sdiff.mpr
      refine ⟨hu, ?_⟩
      intro huJ
      rcases mem_insert.mp huJ with hux | huA
      · subst x
        exact G.loopless.irrefl u hxAdj
      · exact G.loopless.irrefl u (mem_filter.mp huA).2.1
    have hKeep : 8 ≤ bareContacts G J u := by
      have hSub : A ⊆ J.filter (Bare G u) := by
        intro a ha
        exact mem_filter.mpr ⟨mem_insert_of_mem ha, (mem_filter.mp ha).2⟩
      change 8 ≤ (J.filter (Bare G u)).card
      rw [← hAcard]
      exact card_le_card hSub
    have hRetain : 8 ≤ (J ∩ H).card + bareContacts G (J \ H) u := by
      have hPart := bareContacts_partition (G := G) (I := J) (H := H) u
      have hHigh : bareContacts G (J ∩ H) u ≤ (J ∩ H).card := by
        unfold bareContacts
        exact card_filter_le _ _
      rw [← hPart] at hKeep
      omega
    by_cases hLocal : OrdinaryLocal G J
    · have hGrade (y : Fin 67) (hy : y ∈ H) : 5 ≤ bareDegree G y :=
        (by omega : 5 ≤ 6).trans (hLo y hy)
      have hLow (y : Fin 67) (hy : y ∈ J ∩ H) : ordinaryContacts G (lows H) y ≤ 15 := by
        have hInit := actual_initial_profile ctx hH hAlpha hLo hHi y (mem_inter.mp hy).2
        unfold Initial at hInit
        omega
      have hRow (y : Fin 67) (hy : y ∈ J ∩ H) :
          3 * bareDegree G y + ordinaryContacts G (lows H) y ≤ 29 + purity G y :=
        actual_third_row_pointwise ctx hH hAlpha hLo hHi (mem_inter.mp hy).2
      exact nine_root_eight_impossible ctx hH hAlpha hGrade hLow hRow hJind hLocal
        hJcard huJ hKeep hRetain
    · obtain ⟨K, hKind, hKcard, hLost⟩ := exists_ordinary_enlargement hJind hLocal
      have hK10 : K.card = 10 := by rw [hKcard, hJcard]
      have huK : u ∈ H \ K := by
        apply mem_sdiff.mpr
        refine ⟨hu, ?_⟩
        intro huK
        have hLostA : (A \ K).card ≤ 1 := by
          have hSub : A \ K ⊆ J \ K := by
            intro a ha
            exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp ha).1,
              (mem_sdiff.mp ha).2⟩
          exact (card_le_card hSub).trans hLost
        have hSplit := card_sdiff_add_card_inter A K
        rw [hAcard] at hSplit
        have hAinK : 0 < (A ∩ K).card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hAinK
        have haA : a ∈ A := (mem_inter.mp ha).1
        have haK : a ∈ K := (mem_inter.mp ha).2
        have hUA : G.Adj u a := (mem_filter.mp haA).2.1
        exact hKind (by simpa using huK) (by simpa using haK)
          (by intro heq; subst a; exact G.loopless.irrefl u hUA) hUA
      have hKeepK : 7 ≤ bareContacts G K u := by
        have hLostA : (A \ K).card ≤ 1 := by
          have hSub : A \ K ⊆ J \ K := by
            intro a ha
            exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp ha).1,
              (mem_sdiff.mp ha).2⟩
          exact (card_le_card hSub).trans hLost
        have hSplit := card_sdiff_add_card_inter A K
        rw [hAcard] at hSplit
        have hAK : 7 ≤ (A ∩ K).card := by omega
        have hAContacts : (A ∩ K).card ≤ bareContacts G K u := by
          unfold bareContacts
          apply card_le_card
          intro a ha
          exact mem_filter.mpr ⟨(mem_inter.mp ha).2, (mem_filter.mp (mem_inter.mp ha).1).2⟩
        omega
      have hNoSeven := no_seven_bare_contacts_into_ten ctx hH hAlpha hLo hHi hKind hK10 huK
      omega
  simp [purity, hPure]

/-- The third-row sum is available on every actual independent set, using the
grade-eight degree cap, exact `(8,4)` low contacts, and the grade-seven bound. -/
theorem actual_initial_row_three_aggregate
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLo : ∀ y ∈ H, 6 ≤ bareDegree G y) (hHi : ∀ y ∈ H, bareDegree G y ≤ 8)
    (I : Finset (Fin 67)) :
    3 * gradeBonus G H I + (I ∩ H).card ≤ lowCost G H I := by
  have hInitial := actual_initial_profile ctx hH hAlpha hLo hHi
  have h86 (y : Fin 67) (hy : y ∈ I ∩ H) (hb : bareDegree G y = 8) : spokes G H y ≤ 5 :=
    grade_eight_spokes_le_five_of_actual_caps ctx hH hAlpha hLo hHi (mem_inter.mp hy).2 hb
  have h86All (y : Fin 67) (hy : y ∈ H) (hb : bareDegree G y = 8) : spokes G H y ≤ 5 :=
    grade_eight_spokes_le_five_of_actual_caps ctx hH hAlpha hLo hHi hy hb
  have h8 (y : Fin 67) (hy : y ∈ I ∩ H) (hb : bareDegree G y = 8) : G.degree y ≤ 10 := by
    have hAll := actual_initial_profile ctx hH hAlpha hLo hHi
    exact grade_eight_ordinary_degree_le_ten ctx hH hAlpha
      (fun w hw => (by omega : 5 ≤ 6).trans (hLo w hw)) hAll (mem_inter.mp hy).2 hb
  have h84 (y : Fin 67) (hy : y ∈ I ∩ H) (hb : bareDegree G y = 8)
      (hc : spokes G H y = 4) : ordinaryContacts G (lows H) y ≤ 4 := by
    have heq := grade_eight_four_low_contacts_eq_four ctx hH hAlpha ctx.lowGrade
      (fun w hw => ⟨hLo w hw, hHi w hw⟩) h86All (mem_inter.mp hy).2 hb hc
    omega
  have h7 (y : Fin 67) (hy : y ∈ I ∩ H) (hb : bareDegree G y = 7) : G.degree y ≤ 12 :=
    grade_seven_ordinary_degree_le_twelve ctx hH hAlpha hLo hHi (mem_inter.mp hy).2 hb
  exact initial_row_three_aggregate (fun y hy => hInitial y (mem_inter.mp hy).2)
    h86 h8 h84 h7

/-- The fourth-row aggregate is available after actual grade-eight purity. -/
theorem actual_initial_row_four_aggregate
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLo : ∀ y ∈ H, 6 ≤ bareDegree G y) (hHi : ∀ y ∈ H, bareDegree G y ≤ 8)
    (I : Finset (Fin 67)) :
    (6 * gradeBonus G H I + 6 * (I ∩ H).card ≤ spokeDeficit G H I + 2 * lowCost G H I) ∧
      (5 * gradeBonus G H I ≤ 9 * (I ∩ H).card + ordinaryCost G H I) := by
  have hInitial := actual_initial_profile ctx hH hAlpha hLo hHi
  have h86 (y : Fin 67) (hy : y ∈ I ∩ H) (hb : bareDegree G y = 8) : spokes G H y ≤ 5 :=
    grade_eight_spokes_le_five_of_actual_caps ctx hH hAlpha hLo hHi (mem_inter.mp hy).2 hb
  have h8 (y : Fin 67) (hy : y ∈ I ∩ H) (hb : bareDegree G y = 8) :
      G.degree y = 8 ∧ ordinaryContacts G (lows H) y = spokes G H y ∧ 1 ≤ purity G y := by
    have hPure := actual_grade_eight_pure ctx hH hAlpha hLo hHi (mem_inter.mp hy).2 hb
    have hpure : PureAt G y := by
      by_contra hNot
      simp [purity, hNot] at hPure
    have hDeg := pure_vertex_degree_eq_bare_degree hpure
    have hContacts := pure_low_contacts_eq_spokes (H := H) hpure
    exact ⟨hDeg.trans hb, hContacts, hPure⟩
  have h7 (y : Fin 67) (hy : y ∈ I ∩ H) (hb : bareDegree G y = 7) : G.degree y ≤ 12 :=
    grade_seven_ordinary_degree_le_twelve ctx hH hAlpha hLo hHi (mem_inter.mp hy).2 hb
  exact initial_row_four_aggregate (fun y hy => hInitial y (mem_inter.mp hy).2)
    h86 h8 h7

#print axioms actual_grade_eight_pure
#print axioms actual_initial_row_three_aggregate
#print axioms actual_initial_row_four_aggregate
end Erdos151.Order67.RankTenLowDegreeLuna
