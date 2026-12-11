import Order67ThirteenHighTwelveNoEightSixANoTwoDisjointEdges

/-! The six-A high graph contains no triangle. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_six_a_no_triangle
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b d : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card = 6)
    (ha : a ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hb : b ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hd : d ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7))
    (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d) : False := by
  let A := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  have haType := (mem_filter.mp ha).2
  obtain ⟨X, hXA, hXind, hOind, haO, hO2⟩ :=
    rank_twelve_no_eight_six_a_rooted_independent_partition ctx hH hAlpha hSpokes hA6
      (mem_filter.mp ha).1 haType.1 haType.2
  have hbX : b ∈ X := by
    by_contra hbX
    have hbO : b ∈ A \ X := mem_sdiff.mpr ⟨hb, hbX⟩
    exact (hOind (by simpa using haO) (by simpa [A] using hbO) hab.ne) hab
  have hdX : d ∈ X := by
    by_contra hdX
    have hdO : d ∈ A \ X := mem_sdiff.mpr ⟨hd, hdX⟩
    exact (hOind (by simpa using haO) (by simpa [A] using hdO) had.ne) had
  exact (hXind (by simpa using hbX) (by simpa using hdX) hbd.ne) hbd

#print axioms rank_twelve_no_eight_six_a_no_triangle
end Erdos151.Order67
