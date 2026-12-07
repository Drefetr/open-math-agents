import Order67ThirteenHighNineGradeEightCSixMeets

/-! At most one high bare spoke is a sole holder at the centre. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Two high bare spokes of `u`, each with no neighbour in `J` other than `u`,
would replace `u` by an independent pair and produce a forbidden nine-set. -/
theorem grade_eight_c_six_sole_holder_unique
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    {u : Fin 67} (hu8 : bareDegree G u = 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (huJ : u ∈ J) (hJK : J ⊆ lows H ∪ {u})
    {w1 w2 : Fin 67}
    (hw1H : w1 ∈ H) (hw1u : w1 ≠ u)
    (hw2H : w2 ∈ H) (hw2u : w2 ≠ u)
    (hw12 : w1 ≠ w2)
    (hbare1 : Bare G u w1) (hbare2 : Bare G u w2)
    (hsole1 : ∀ x ∈ J, x ≠ u → ¬ G.Adj w1 x)
    (hsole2 : ∀ x ∈ J, x ≠ u → ¬ G.Adj w2 x) : False := by
  classical
  have hw1J : w1 ∉ J := by
    intro hw
    rcases mem_union.mp (hJK hw) with hL | hU
    · exact (mem_sdiff.mp hL).2 hw1H
    · exact hw1u (mem_singleton.mp hU)
  have hw2J : w2 ∉ J := by
    intro hw
    rcases mem_union.mp (hJK hw) with hL | hU
    · exact (mem_sdiff.mp hL).2 hw2H
    · exact hw2u (mem_singleton.mp hU)
  have hw2erase : w2 ∉ J.erase u := fun h => hw2J (mem_of_mem_erase h)
  have hw1erase : w1 ∉ J.erase u := fun h => hw1J (mem_of_mem_erase h)
  have hw1ins : w1 ∉ insert w2 (J.erase u) := by
    intro h
    rcases mem_insert.mp h with hEq | hE
    · exact hw12 hEq
    · exact hw1erase hE
  have hindErase : G.IsIndepSet (↑(J.erase u) : Set (Fin 67)) := by
    intro x hx y hy hxy hadj
    exact hJ (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hadj
  have hMiss2 : ∀ x ∈ J.erase u, ¬ G.Adj w2 x := by
    intro x hx
    exact hsole2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
  have hind2 : G.IsIndepSet (↑(insert w2 (J.erase u)) : Set (Fin 67)) :=
    indep_insert_of_misses hindErase hMiss2
  have hIndA := bareNeighbors_independent G univ u
  have hw1A : w1 ∈ (univ : Finset (Fin 67)).filter (Bare G u) :=
    mem_filter.mpr ⟨mem_univ _, hbare1⟩
  have hw2A : w2 ∈ (univ : Finset (Fin 67)).filter (Bare G u) :=
    mem_filter.mpr ⟨mem_univ _, hbare2⟩
  have hnot12 : ¬ G.Adj w1 w2 := fun hadj => hIndA hw1A hw2A hw12 hadj
  have hMiss1 : ∀ x ∈ insert w2 (J.erase u), ¬ G.Adj w1 x := by
    intro x hx
    rcases mem_insert.mp hx with hEq | hE
    · rw [hEq]
      exact hnot12
    · exact hsole1 x (mem_of_mem_erase hE) (ne_of_mem_erase hE)
  have hJ' : G.IsIndepSet
      (↑(insert w1 (insert w2 (J.erase u))) : Set (Fin 67)) :=
    indep_insert_of_misses hind2 hMiss1
  have hcard : (insert w1 (insert w2 (J.erase u))).card = 9 := by
    rw [card_insert_of_notMem hw1ins, card_insert_of_notMem hw2erase,
      card_erase_of_mem huJ, hJ8]
  have hLocal := ordinary_local_of_maximum_independent hJ' (hcard.trans hAlpha.symm)
  have hFloor : 52 ≤ effective G (insert w1 (insert w2 (J.erase u))) :=
    effective_floor_at_local_nine hG hNo14 hJ' hLocal hcard
  have hEraseB : (∑ x ∈ J.erase u, bareDegree G x) ≤ 7 * 5 := by
    have hEach : ∀ x ∈ J.erase u, bareDegree G x ≤ 5 := by
      intro x hx
      have hxJ := mem_of_mem_erase hx
      have hxu := ne_of_mem_erase hx
      rcases mem_union.mp (hJK hxJ) with hL | hU
      · exact hLow x (mem_sdiff.mp hL).2
      · exact absurd (mem_singleton.mp hU) hxu
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, card_erase_of_mem huJ, hJ8] at h
    omega
  have hB : (∑ x ∈ insert w1 (insert w2 (J.erase u)), bareDegree G x) ≤ 51 := by
    rw [sum_insert hw1ins, sum_insert hw2erase]
    have h1 : bareDegree G w1 ≤ 8 := hGrade w1 hw1H
    have h2 : bareDegree G w2 ≤ 8 := hGrade w2 hw2H
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ'
  change (∑ x ∈ insert w1 (insert w2 (J.erase u)), bareDegree G x) =
    effective G (insert w1 (insert w2 (J.erase u))) + _ at hRaw
  omega

#print axioms grade_eight_c_six_sole_holder_unique

end Erdos151.Order67.ElevenHighThirteen
