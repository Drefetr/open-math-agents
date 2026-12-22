import Order67ThirteenHighNineGradeEightPairTypes

/-! Omitted highs meet every eight-set in the low-plus-centre graph. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- An independent eight-set in `lows H ∪ {u}` containing `u` meets every high
other than `u` and `v`. -/
theorem grade_eight_c_six_meets_omitted
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    {u : Fin 67} (hu8 : bareDegree G u = 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (huJ : u ∈ J) (hJK : J ⊆ lows H ∪ {u})
    {w : Fin 67} (hwH : w ∈ H) (hwu : w ≠ u)
    (hMiss : ∀ x ∈ J, ¬ G.Adj w x) : False := by
  classical
  have hwJ : w ∉ J := by
    intro hw
    have h := hJK hw
    rcases mem_union.mp h with hL | hU
    · exact (mem_sdiff.mp hL).2 hwH
    · exact hwu (mem_singleton.mp hU)
  have hJ' : G.IsIndepSet (↑(insert w J) : Set (Fin 67)) :=
    indep_insert_of_misses hJ hMiss
  have hI9 : (insert w J).card = 9 := by
    rw [card_insert_of_notMem hwJ, hJ8]
  have hLocal := ordinary_local_of_maximum_independent hJ' (hI9.trans hAlpha.symm)
  have hFloor : 52 ≤ effective G (insert w J) :=
    effective_floor_at_local_nine hG hNo14 hJ' hLocal hI9
  have hBJ : (∑ x ∈ J, bareDegree G x) ≤ 43 := by
    have hErase : (∑ x ∈ J.erase u, bareDegree G x) ≤ 7 * 5 := by
      have hEach : ∀ x ∈ J.erase u, bareDegree G x ≤ 5 := by
        intro x hx
        have hxJ := mem_of_mem_erase hx
        rcases mem_union.mp (hJK hxJ) with hL | hU
        · exact hLow x (mem_sdiff.mp hL).2
        · exact absurd (mem_singleton.mp hU) (ne_of_mem_erase hx)
      have h := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, card_erase_of_mem huJ, hJ8] at h
      omega
    have hPart := sum_erase_add J (bareDegree G) huJ
    omega
  have hBinsert : (∑ x ∈ insert w J, bareDegree G x) ≤ 51 := by
    rw [sum_insert hwJ]
    have hwB : bareDegree G w ≤ 8 := hGrade w hwH
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ'
  change (∑ x ∈ insert w J, bareDegree G x) =
    effective G (insert w J) + _ at hRaw
  omega

#print axioms grade_eight_c_six_meets_omitted

end Erdos151.Order67.ElevenHighThirteen
