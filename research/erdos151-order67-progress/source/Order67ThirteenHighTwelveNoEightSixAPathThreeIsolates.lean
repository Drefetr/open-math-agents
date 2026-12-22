import Order67ThirteenHighTwelveNoEightSixASingleEdgeImpossible

/-! A three-vertex A path has exactly three isolated A vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_six_a_path_three_isolates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hd : d ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hab : G.Adj a b) (hbd : G.Adj b d) (had : a ≠ d) :
    (sixAIsolates G H).card = 3 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let N := A.filter (G.Adj b)
  have hDeg : N.card ≤ 2 := rank_twelve_no_eight_six_a_induced_degree_le_two c hH hAlpha hSpokes hA6 hb
  have hTripleSub : ({a,b,d} : Finset (Fin 67)) ⊆ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTriple3 : ({a,b,d} : Finset (Fin 67)).card = 3 := by simp [hab.ne, hbd.ne, had]
  have hOutside3 : (A \ {a,b,d}).card = 3 := by
    rw [card_sdiff_of_subset hTripleSub, hTriple3]
    change A.card = 6 at hA6
    omega
  have hSub : A \ {a,b,d} ⊆ sixAIsolates G H := by
    intro x hx
    have hxA := (mem_sdiff.mp hx).1
    have hxNot := (mem_sdiff.mp hx).2
    have hxa : x ≠ a := fun he => hxNot (by simp [he])
    have hxb : x ≠ b := fun he => hxNot (by simp [he])
    have hxd : x ≠ d := fun he => hxNot (by simp [he])
    apply mem_filter.mpr
    refine ⟨hxA, ?_⟩
    intro y hy hxy
    have hCenter := rank_twelve_no_eight_six_a_two_edges_common_center c hH hAlpha hSpokes
      hA6 ha hb hd hxA hy hab hbd had hxy
    have hyb : y = b := hCenter.resolve_left hxb
    subst y
    have hSubN : ({a,d,x} : Finset (Fin 67)) ⊆ N := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      . exact mem_filter.mpr ⟨ha, hab.symm⟩
      . exact mem_filter.mpr ⟨hd, hbd⟩
      . exact mem_filter.mpr ⟨hxA, hxy.symm⟩
    have hThree : ({a,d,x} : Finset (Fin 67)).card = 3 := by simp [had, Ne.symm hxa, Ne.symm hxd]
    have hc := card_le_card hSubN
    omega
  have hLower := card_le_card hSub
  have hUpper := rank_twelve_no_eight_six_a_edge_isolates_le_three c hH hAlpha hSpokes hA6 ha hb hab
  omega

#print axioms rank_twelve_no_eight_six_a_path_three_isolates
end Erdos151.Order67
