import Order67ThirteenHighTwelveNoEightSixAPathImpossible

/-! The six-A high graph is independent. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_six_a_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6) :
    G.IsIndepSet (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  change G.IsIndepSet A
  intro a ha b hb habNe hab
  have ha' : a ∈ A := by simpa using ha
  have hb' : b ∈ A := by simpa using hb
  have hOnly : ∀ x ∈ A, ∀ y ∈ A, G.Adj x y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro x hx y hy hxy
    by_cases hxa : x = a
    . subst x
      by_cases hyb : y = b
      . exact Or.inl ⟨rfl, hyb⟩
      . exfalso
        exact rank_twelve_no_eight_six_a_path_impossible ctx hH hAlpha hSpokes hA6 hy ha' hb'
          hxy.symm hab hyb
    . by_cases hxb : x = b
      . subst x
        by_cases hya : y = a
        . exact Or.inr ⟨rfl, hya⟩
        . exfalso
          exact rank_twelve_no_eight_six_a_path_impossible ctx hH hAlpha hSpokes hA6 ha' hb' hy
            hab hxy (Ne.symm hya)
      . by_cases hya : y = a
        . subst y
          exfalso
          exact rank_twelve_no_eight_six_a_path_impossible ctx hH hAlpha hSpokes hA6 hx ha' hb'
            hxy hab hxb
        . by_cases hyb : y = b
          . subst y
            exfalso
            exact rank_twelve_no_eight_six_a_path_impossible ctx hH hAlpha hSpokes hA6 ha' hb' hx
              hab hxy.symm (Ne.symm hxa)
          . exfalso
            have hDisj : Disjoint ({a,b} : Finset (Fin 67)) {x,y} := by
              apply Finset.disjoint_left.mpr
              intro z hz1 hz2
              simp only [mem_insert, mem_singleton] at hz1 hz2
              rcases hz1 with rfl | rfl <;> rcases hz2 with he | he <;> subst z <;> contradiction
            exact rank_twelve_no_eight_six_a_matching_le_one ctx hH hAlpha hSpokes hA6 ha' hb' hx hy hab hxy hDisj
  exact rank_twelve_no_eight_six_a_single_edge_impossible ctx hH hAlpha hSpokes hA6 ha' hb' hab hOnly

#print axioms rank_twelve_no_eight_six_a_independent
end Erdos151.Order67
