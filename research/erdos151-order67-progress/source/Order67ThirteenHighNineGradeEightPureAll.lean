import Order67ThirteenHighNineGradeEightNoNine

/-! Every grade-eight high is pure at thirteen highs and independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A grade-eight high at thirteen highs has no non-bare neighbour. -/
theorem grade_eight_pure_thirteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) :
    ∀ x, G.Adj u x → Bare G u x := by
  classical
  intro x hx
  by_contra hnb
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (a : Fin 67) (ha : a ∈ A) : Bare G u a := (mem_filter.mp ha).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hxNotA : x ∉ A := fun h => hnb (hOld x h)
  have hMiss : ∀ a ∈ A, ¬ G.Adj x a := by
    intro a ha hadj
    exact (hOld a ha).2 ⟨x, hx.symm, hadj⟩
  have hxne : x ≠ u := fun h => G.irrefl (h ▸ hx)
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
  have hSubA : A ⊆ I := fun a ha => mem_insert_of_mem ha
  exact thirteen_no_nine_containing_grade_eight_bare hG hNo14 hH hAlpha
    hHigh hLow hSpokes hGrade hu hu8 I hI hI9 huI (by
      intro a ha
      exact hSubA (by simpa [A] using ha))

#print axioms grade_eight_pure_thirteen

end Erdos151.Order67.ElevenHighThirteen
