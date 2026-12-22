import Order67ThirteenHighNineGradeEightPairSwap
import Order67TwelveHighNineGradeSevenSmall

/-! Grade-eight highs with at least five low bare spokes are impossible at thirteen highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- No grade-eight high has five or more low bare spokes at thirteen highs. -/
theorem grade_eight_impossible_of_five_low_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8)
    (hc : 5 ≤ spokes G H u) : False := by
  classical
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA8 : A.card = 8 := hu8
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (z : Fin 67) (hz : z ∈ A) : Bare G u z := (mem_filter.mp hz).2
  have huA : u ∉ A := fun h => G.irrefl (hOld u h).1
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hDomG : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
    intro x hxNotA
    by_cases hxu : x = u
    · subst x
      obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < A.card)
      exact ⟨a, ha, (hOld a ha).1⟩
    · exact grade_eight_dominates_thirteen hG hNo14 hH hAlpha
        hHigh hLow hSpokes hGrade hu hu8 x (by simpa [A] using hxNotA)
  have hClique : ∀ a ∈ A, ∀ x y,
      OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
        x ≠ y → G.Adj x y := by
    intro a ha x y hx hy hxy
    change a ∈ (univ.filter (Bare G u)) at ha
    change OrdinaryPrivateAt G (univ.filter (Bare G u)) a x at hx
    change OrdinaryPrivateAt G (univ.filter (Bare G u)) a y at hy
    by_contra hMiss
    exact grade_eight_no_private_pair_of_five_low_spokes hG hNo14 hH hAlpha
      hHigh hLow hSpokes hGrade hu hu8 hc ha hx hy hxy hMiss
  have hLocal : OrdinaryLocal G A := ⟨hDomG, hClique⟩
  have hRetain : 5 ≤ bareContacts G A u := by
    have hFull : bareContacts G A u = A.card := by
      change (A.filter (Bare G u)).card = A.card
      rw [filter_eq_self.mpr hOld]
    omega
  exact (eight_not_ordinary_local_of_five_bare_contacts hG hDegree
    hA hA8 huA hRetain) hLocal

#print axioms grade_eight_impossible_of_five_low_spokes

end Erdos151.Order67.ElevenHighThirteen
