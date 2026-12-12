import Order67ThirteenHighTen445477Lift
import Order67ThirteenHighTenJointDegreeRefinement

/-! Graph callers for the two 445/477 residual atlas shapes. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ManyHigh (bareRow)
open scoped Classical

def targetPair445 (i : Fin 13) : Finset (Fin 13) :=
  if i.val < 2 then {7,10} else if i.val < 4 then {6,11} else if i.val = 4 then {9,10} else {8,11}

def targetSupport445 (i : Fin 13) : Finset (Fin 13) :=
  if i.val < 2 ∨ i.val = 4 then {7,9,10,11,12} else {6,8,10,11,12}

def targetPair477 (i : Fin 13) : Finset (Fin 13) :=
  if i.val = 0 then {7,8} else if i.val = 1 then {6,8} else if i.val = 2 then {7,9} else if i.val = 3 then {6,9} else if i.val = 4 then {8,11} else {9,10}

def targetSupport477 (i : Fin 13) : Finset (Fin 13) :=
  if i.val % 2 = 0 then {7,8,9,11,12} else {6,8,9,10,12}

private theorem row445 (i : Fin 13) (hi : i.val < 6) :
    (highNeighbors Shape445363 i).card = 3 ∧
    (∑ j ∈ highNeighbors Shape445363 i, atlasCap445477 j) = 28 := by
  fin_cases i
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num at hi

private theorem row477 (i : Fin 13) (hi : i.val < 6) :
    (highNeighbors Shape477713 i).card = 3 ∧
    (∑ j ∈ highNeighbors Shape477713 i, atlasCap445477 j) = 28 := by
  fin_cases i
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num at hi

private theorem small_row_445 (i : Fin 13) (hi : i.val ≠ 12) :
    (highNeighbors Shape445363 i).card ≤ 4 := by
  have h : ∀ j : Fin 13, j.val ≠ 12 → (highNeighbors Shape445363 j).card ≤ 4 := by
    decide
  exact h i hi

private theorem small_row_477 (i : Fin 13) (hi : i.val ≠ 12) :
    (highNeighbors Shape477713 i).card ≤ 4 := by
  have h : ∀ j : Fin 13, j.val ≠ 12 → (highNeighbors Shape477713 j).card ≤ 4 := by
    decide
  exact h i hi

private theorem profile445 (i : Fin 13) (hi : i.val < 6) :
    ∀ a b : Fin 13, a ∈ pairPool Shape445363 i → b ∈ pairPool Shape445363 i →
      a ≠ b → ¬ Shape445363.Adj a b →
      excess Shape445363 i (highNeighbors Shape445363 i ∪ insert a ({b} : Finset (Fin 13))) ≤ 2 →
      insert a ({b} : Finset (Fin 13)) = targetPair445 i := by
  intro a b ha hb hab hne hex
  fin_cases i
  · simpa [targetPair445] using pair_profile_445_A a b ha hb hab hne hex
  · simpa [targetPair445] using pair_profile_445_B a b ha hb hab hne hex
  · simpa [targetPair445] using pair_profile_445_C a b ha hb hab hne hex
  · simpa [targetPair445] using pair_profile_445_D a b ha hb hab hne hex
  · simpa [targetPair445] using pair_profile_445_E a b ha hb hab hne
  · simpa [targetPair445] using pair_profile_445_F a b ha hb hab hne
  all_goals norm_num at hi

private theorem profile477 (i : Fin 13) (hi : i.val < 6) :
    ∀ a b : Fin 13, a ∈ pairPool Shape477713 i → b ∈ pairPool Shape477713 i →
      a ≠ b → ¬ Shape477713.Adj a b →
      excess Shape477713 i (highNeighbors Shape477713 i ∪ insert a ({b} : Finset (Fin 13))) ≤ 2 →
      insert a ({b} : Finset (Fin 13)) = targetPair477 i := by
  intro a b ha hb hab hne hex
  fin_cases i
  · simpa [targetPair477] using pair_profile_477_A a b ha hb hab hne hex
  · simpa [targetPair477] using pair_profile_477_B a b ha hb hab hne hex
  · simpa [targetPair477] using pair_profile_477_C a b ha hb hab hne
  · simpa [targetPair477] using pair_profile_477_D a b ha hb hab hne
  · simpa [targetPair477] using pair_profile_477_E a b ha hb hab hne
  · simpa [targetPair477] using pair_profile_477_F a b ha hb hab hne
  all_goals norm_num at hi

private theorem target445_data (i : Fin 13) (hi : i.val < 6) :
    highNeighbors Shape445363 i ∪ targetPair445 i = targetSupport445 i ∧
    (∑ j ∈ targetSupport445 i, atlasCap445477 j) = 46 ∧
    excess Shape445363 i (targetSupport445 i) = 2 := by
  fin_cases i
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num at hi

private theorem target477_data (i : Fin 13) (hi : i.val < 6) :
    highNeighbors Shape477713 i ∪ targetPair477 i = targetSupport477 i ∧
    (∑ j ∈ targetSupport477 i, atlasCap445477 j) = 46 ∧
    excess Shape477713 i (targetSupport477 i) = 2 := by
  fin_cases i
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  all_goals norm_num at hi

theorem cap_budget : ∀ S : Finset (Fin 13),
    (∑ j ∈ S, atlasCap445477 j) ≤ 9 * S.card + 1 := by
  classical
  intro S
  let v : Fin 13 := ⟨12, by omega⟩
  have hCapSum : S.sum atlasCap445477 =
      9 * S.card + S.sum (fun j => if j.val = 12 then 1 else 0) := by
    calc
      _ = S.sum (fun j => 9 + (if j.val = 12 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases h : j.val = 12 <;> simp [atlasCap445477, h]
      _ = S.sum (fun _ => 9) + S.sum (fun j => if j.val = 12 then 1 else 0) := by
        rw [Finset.sum_add_distrib]
      _ = 9 * S.card + S.sum (fun j => if j.val = 12 then 1 else 0) := by
        simp [Nat.mul_comm]
  have hFilter : S.filter (fun j : Fin 13 => j.val = 12) ⊆ {v} := by
    intro j hj
    simp only [Finset.mem_filter] at hj
    simp only [Finset.mem_singleton]
    apply Fin.ext
    simpa [v] using hj.2
  have hIndicator : S.sum (fun j => if j.val = 12 then 1 else 0) ≤ 1 := by
    have hEq : S.sum (fun j => if j.val = 12 then 1 else 0) =
        (S.filter (fun j : Fin 13 => j.val = 12)).card := by
      rw [← Finset.sum_filter]
      simp
    rw [hEq]
    exact (Finset.card_le_card hFilter).trans (by simp)
  rw [hCapSum]
  omega

theorem cap445 {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j)) :
    ∀ j, bareDegree G (e j) ≤ atlasCap445477 j := by
  intro j
  have hTop := (bare_degree_le_independence_number G (e j)).trans_eq hAlpha
  by_cases hj : j.val = 12
  · simpa [atlasCap445477, hj] using hTop
  · have hContacts : bareContacts G H (e j) = (highNeighbors Shape445363 j).card := by
      have h := labeled_contacts (G := G) (e := e) hAdj univ j
      rw [hImage] at h
      simpa [highNeighbors] using h.symm
    have hSmall : bareContacts G H (e j) ≤ 4 := by
      rw [hContacts]
      exact small_row_445 j hj
    by_cases h10 : bareDegree G (e j) = 10
    · have hFive := grade_ten_needs_five_high_bare_contacts (ctx := ctx) hAlpha h10
      omega
    · have h9 : bareDegree G (e j) ≤ 9 := by omega
      simpa [atlasCap445477, hj] using h9

theorem cap477 {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j)) :
    ∀ j, bareDegree G (e j) ≤ atlasCap445477 j := by
  intro j
  have hTop := (bare_degree_le_independence_number G (e j)).trans_eq hAlpha
  by_cases hj : j.val = 12
  · simpa [atlasCap445477, hj] using hTop
  · have hContacts : bareContacts G H (e j) = (highNeighbors Shape477713 j).card := by
      have h := labeled_contacts (G := G) (e := e) hAdj univ j
      rw [hImage] at h
      simpa [highNeighbors] using h.symm
    have hSmall : bareContacts G H (e j) ≤ 4 := by
      rw [hContacts]
      exact small_row_477 j hj
    by_cases h10 : bareDegree G (e j) = 10
    · have hFive := grade_ten_needs_five_high_bare_contacts (ctx := ctx) hAlpha h10
      omega
    · have h9 : bareDegree G (e j) ≤ 9 := by omega
      simpa [atlasCap445477, hj] using h9

theorem grade_nine_shape445_original_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hi : i.val < 6) (hiH : e i ∈ H)
    (hiGrade : bareDegree G (e i) = 9) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      e i ∉ J ∧ selectedLabels e J = targetSupport445 i ∧
      ∀ j ∈ targetSupport445 i, bareDegree G (e j) = atlasCap445477 j := by
  have hr := row445 i hi
  have hd := target445_data i hi
  have hCap := cap445 ctx hAlpha hImage hAdj
  have hProfile : ∀ J : Finset (Fin 67), ∀ a b : Fin 13,
      a ∈ pairPool Shape445363 i → b ∈ pairPool Shape445363 i → a ≠ b →
      ¬ Shape445363.Adj a b → excess Shape445363 i (selectedLabels e J) ≤ 2 →
      44 + excess Shape445363 i (selectedLabels e J) ≤
        (∑ j ∈ selectedLabels e J, atlasCap445477 j) →
      selectedLabels e J = highNeighbors Shape445363 i ∪ insert a ({b} : Finset (Fin 13)) →
      insert a ({b} : Finset (Fin 13)) = targetPair445 i := by
    intro J a b ha hb hab hne hEx hCapLower hRep
    have hCandidate : excess Shape445363 i
        (highNeighbors Shape445363 i ∪ insert a ({b} : Finset (Fin 13))) ≤ 2 := by
      rw [← hRep]
      exact hEx
    exact profile445 i hi a b ha hb hab hne hCandidate
  have hTargetCap : (∑ j ∈ targetSupport445 i, atlasCap445477 j) =
      44 + excess Shape445363 i (targetSupport445 i) := by
    rw [hd.2.2]
    exact hd.2.1
  exact grade_nine_graph_selected_support ctx hH hAlpha hHigh hImage hAdj i hiH hiGrade
    (targetPair445 i) (targetSupport445 i) hr.1 (by omega) hCap cap_budget hProfile
    hd.1 hTargetCap

theorem grade_nine_shape477_original_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hi : i.val < 6) (hiH : e i ∈ H)
    (hiGrade : bareDegree G (e i) = 9) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 10 ∧
      e i ∉ J ∧ selectedLabels e J = targetSupport477 i ∧
      ∀ j ∈ targetSupport477 i, bareDegree G (e j) = atlasCap445477 j := by
  have hr := row477 i hi
  have hd := target477_data i hi
  have hCap := cap477 ctx hAlpha hImage hAdj
  have hProfile : ∀ J : Finset (Fin 67), ∀ a b : Fin 13,
      a ∈ pairPool Shape477713 i → b ∈ pairPool Shape477713 i → a ≠ b →
      ¬ Shape477713.Adj a b → excess Shape477713 i (selectedLabels e J) ≤ 2 →
      44 + excess Shape477713 i (selectedLabels e J) ≤
        (∑ j ∈ selectedLabels e J, atlasCap445477 j) →
      selectedLabels e J = highNeighbors Shape477713 i ∪ insert a ({b} : Finset (Fin 13)) →
      insert a ({b} : Finset (Fin 13)) = targetPair477 i := by
    intro J a b ha hb hab hne hEx hCapLower hRep
    have hCandidate : excess Shape477713 i
        (highNeighbors Shape477713 i ∪ insert a ({b} : Finset (Fin 13))) ≤ 2 := by
      rw [← hRep]
      exact hEx
    exact profile477 i hi a b ha hb hab hne hCandidate
  have hTargetCap : (∑ j ∈ targetSupport477 i, atlasCap445477 j) =
      44 + excess Shape477713 i (targetSupport477 i) := by
    rw [hd.2.2]
    exact hd.2.1
  exact grade_nine_graph_selected_support ctx hH hAlpha hHigh hImage hAdj i hiH hiGrade
    (targetPair477 i) (targetSupport477 i) hr.1 (by omega) hCap cap_budget hProfile
    hd.1 hTargetCap

theorem shape445_grade_ten_only_at_label12
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hi10 : bareDegree G (e i) = 10) : i.val = 12 := by
  have hCap := cap445 ctx hAlpha hImage hAdj i
  by_contra hne
  have hle : atlasCap445477 i = 9 := by simp [atlasCap445477, hne]
  omega

theorem shape477_grade_ten_only_at_label12
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hAlpha : G.indepNum = 10)
    (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hi10 : bareDegree G (e i) = 10) : i.val = 12 := by
  have hCap := cap477 ctx hAlpha hImage hAdj i
  by_contra hne
  have hle : atlasCap445477 i = 9 := by simp [atlasCap445477, hne]
  omega

theorem grade_nine_shape445_forces_label12_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape445363.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hi : i.val < 6) (hiH : e i ∈ H)
    (hiGrade : bareDegree G (e i) = 9) :
    bareDegree G (e ⟨12, by omega⟩) = 10 := by
  obtain ⟨J, hJ, hLocal, hJcard, hiJ, hSupport, hCaps⟩ :=
    grade_nine_shape445_original_support ctx hH hAlpha hHigh hImage hAdj i hi hiH hiGrade
  have h12all : ∀ j : Fin 13, j.val < 6 →
      (⟨12, by decide⟩ : Fin 13) ∈ targetSupport445 j := by decide +revert
  have h12 := h12all i hi
  have h := hCaps ⟨12, by decide⟩ h12
  simpa [atlasCap445477] using h

theorem grade_nine_shape477_forces_label12_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hImage : univ.map e = H)
    (hAdj : ∀ i j, Shape477713.Adj i j ↔ Bare G (e i) (e j))
    (i : Fin 13) (hi : i.val < 6) (hiH : e i ∈ H)
    (hiGrade : bareDegree G (e i) = 9) :
    bareDegree G (e ⟨12, by omega⟩) = 10 := by
  obtain ⟨J, hJ, hLocal, hJcard, hiJ, hSupport, hCaps⟩ :=
    grade_nine_shape477_original_support ctx hH hAlpha hHigh hImage hAdj i hi hiH hiGrade
  have h12all : ∀ j : Fin 13, j.val < 6 →
      (⟨12, by decide⟩ : Fin 13) ∈ targetSupport477 j := by decide +revert
  have h12 := h12all i hi
  have h := hCaps ⟨12, by decide⟩ h12
  simpa [atlasCap445477] using h

end Erdos151.Order67.RankTenJoint
