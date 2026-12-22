import Order67ThirteenHighNineGradeEightOrdinary

/-! A grade-eight bare neighbourhood dominates the graph with the centre removed. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- At thirteen highs the bare eight-neighbourhood of a grade-eight high dominates `G - u`. -/
theorem grade_eight_dominates_thirteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) :
    ∀ x ∉ (univ.filter (Bare G u)), ∃ a ∈ (univ.filter (Bare G u)), G.Adj x a := by
  classical
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  change ∀ x ∉ A, ∃ a ∈ A, G.Adj x a
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G u v := (mem_filter.mp hv).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hOrdLow : ∀ v ∈ H,
      ordinaryContacts G (lows H) v ≤ 5 + 3 * (8 - bareDegree G v) :=
    fun v hv => grade_eight_ordinary_low_cap_thirteen hG hNo14 hH hAlpha
      hHigh hLow hSpokes hGrade hv
  intro x hxNotA
  by_contra! hMiss
  have hxne : x ≠ u := by
    intro hxu
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
    exact hMiss a ha (hxu ▸ (hOld a ha).1)
  let I := insert x A
  have hI : G.IsIndepSet I := indep_insert_of_misses hA hMiss
  have hI9 : I.card = 9 := by
    change (insert x A).card = 9
    rw [card_insert_of_notMem hxNotA, hA8]
  have huI : u ∉ I := by
    intro h
    rcases mem_insert.mp h with hxu | huA'
    · exact hxne hxu.symm
    · exact huA huA'
  have hKeep : 8 ≤ bareContacts G I u := by
    rw [← hA8]
    exact card_le_card (show A ⊆ I.filter (Bare G u) from fun v hv =>
      mem_filter.mpr ⟨mem_insert_of_mem hv, hOld v hv⟩)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hPrivate := ordinary_private_budget_of_local (P := ∅) hG hLocal
    (empty_subset _) (by simp)
  change (oneContact G I (univ \ I)).card + (∅ : Finset (Fin 67)).card ≤
    2 * I.card at hPrivate
  have hPrivate18 : (oneContact G I (univ \ I)).card + 0 ≤ 18 := by
    simpa [hI9] using hPrivate
  have hRow := nine_retained_width_thirteen_highs hG hNo14 hH hAlpha hLow hGrade
    hOrdLow hI hI9 hu huI (by omega : 2 ≤ 8) hKeep hPrivate18
  omega

#print axioms grade_eight_dominates_thirteen

end Erdos151.Order67.ElevenHighThirteen
