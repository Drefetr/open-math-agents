import Order67ThirteenHighNineGradeEightExtra

/-! Purity and ordinary-high-degree classification for grade-eight highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- With at least five low bare spokes a grade-eight high is pure. -/
theorem grade_eight_pure_of_five_low_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu8 : bareDegree G u = 8) (hc : 5 ≤ spokes G H u) :
    ∀ x, G.Adj u x → Bare G u x := by
  intro x hx
  by_contra hnb
  exact hnb (nine_grade_eight_low_extras_forbidden hG hNo14 hAlpha hLow hu8
    (by omega) (Or.inl hc) hx)

open Classical in
/-- With exactly four low bare spokes every non-bare neighbour is high. -/
theorem grade_eight_extra_mem_high_of_four_low_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu8 : bareDegree G u = 8) (hc : spokes G H u = 4)
    {x : Fin 67} (hx : x ∈ G.neighborFinset u \ (univ.filter (Bare G u))) :
    x ∈ H := by
  by_contra hxLow
  have hAdj : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1
  have hnb : ¬ Bare G u x := fun hb =>
    (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, hb⟩)
  exact hnb (nine_grade_eight_low_extras_forbidden hG hNo14 hAlpha hLow hu8
    (by omega) (Or.inr hxLow) hAdj)

open Classical in
/-- A non-pure grade-eight high sends at least five ordinary edges into the highs. -/
theorem grade_eight_nonpure_high_contacts
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu8 : bareDegree G u = 8)
    (hE : (G.neighborFinset u \ (univ.filter (Bare G u))).card = 2) :
    5 ≤ ordinaryContacts G H u := by
  classical
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let E := G.neighborFinset u \ B
  change E.card = 2 at hE
  have hB8 : B.card = 8 := hu8
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  change bareDegree G u = spokes G H u + bareContacts G H u at hSplit
  have hBareSub : H.filter (Bare G u) ⊆ H.filter (G.Adj u) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hBareLower : bareContacts G H u ≤ ordinaryContacts G H u :=
    card_le_card hBareSub
  by_cases hc4 : 4 ≤ spokes G H u
  · have hcLe : spokes G H u ≤ 4 := by
      by_contra hc5
      have hFive : 5 ≤ spokes G H u := by omega
      obtain ⟨x, hxE⟩ := card_pos.mp (show 0 < E.card by omega)
      have hAdj : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hxE).1
      have hnb : ¬ Bare G u x := fun hb =>
        (mem_sdiff.mp hxE).2 (mem_filter.mpr ⟨mem_univ _, hb⟩)
      exact hnb (nine_grade_eight_low_extras_forbidden hG hNo14 hAlpha hLow hu8
        (by omega) (Or.inl hFive) hAdj)
    have hcEq : spokes G H u = 4 := le_antisymm hcLe hc4
    have htEq : bareContacts G H u = 4 := by omega
    have hEhigh : E ⊆ H := by
      intro x hxE
      exact grade_eight_extra_mem_high_of_four_low_spokes hG hNo14 hAlpha hLow
        hu8 hcEq (by simpa [E, B] using hxE)
    have hSub : H.filter (Bare G u) ∪ E ⊆ H.filter (G.Adj u) := by
      intro x hx
      rcases mem_union.mp hx with hxB | hxE
      · have hxH := (mem_filter.mp hxB).1
        exact mem_filter.mpr ⟨hxH, (mem_filter.mp hxB).2.1⟩
      · have hxH := hEhigh hxE
        have hAdj : G.Adj u x := (G.mem_neighborFinset u x).mp (mem_sdiff.mp hxE).1
        exact mem_filter.mpr ⟨hxH, hAdj⟩
    have hDis : Disjoint (H.filter (Bare G u)) E := by
      apply Finset.disjoint_left.mpr
      intro x hxB hxE
      exact (mem_sdiff.mp hxE).2
        (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxB).2⟩)
    have hCard : (H.filter (Bare G u) ∪ E).card = 6 := by
      rw [card_union_of_disjoint hDis]
      change bareContacts G H u + E.card = 6
      rw [htEq, hE]
    have hLower : 6 ≤ ordinaryContacts G H u := by
      rw [← hCard]
      exact card_le_card hSub
    omega
  · have htFive : 5 ≤ bareContacts G H u := by omega
    omega

#print axioms grade_eight_pure_of_five_low_spokes
#print axioms grade_eight_extra_mem_high_of_four_low_spokes
#print axioms grade_eight_nonpure_high_contacts

end Erdos151.Order67.ElevenHighThirteen
