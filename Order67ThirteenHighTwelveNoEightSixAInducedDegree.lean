import Order67ThirteenHighTwelveNoEightSixARootedPartition

/-! In the six-A high graph, each vertex has at most two A neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_six_a_induced_degree_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (hx : x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) :
    ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).filter (G.Adj x)).card ≤ 2 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let N := A.filter (G.Adj x)
  change N.card ≤ 2
  by_contra hn
  have hN : 3 ≤ N.card := by omega
  obtain ⟨y, hyN⟩ := card_pos.mp (by omega : 0 < N.card)
  have hyA := (mem_filter.mp hyN).1
  have hxy := (mem_filter.mp hyN).2
  have hyType := (mem_filter.mp hyA).2
  obtain ⟨X, hXA, hXind, hOind, hyO, hO2⟩ :=
    rank_twelve_no_eight_six_a_rooted_independent_partition c hH hAlpha hSpokes hA6
      (mem_filter.mp hyA).1 hyType.1 hyType.2
  change (A \ X).card ≤ 2 at hO2
  have hxX : x ∈ X := by
    by_contra hxNot
    have hxO : x ∈ A \ X := mem_sdiff.mpr ⟨hx, hxNot⟩
    have hyO' : y ∈ A \ X := hyO
    exact (hOind (by simpa [A] using hxO) (by simpa [A] using hyO') hxy.ne) hxy
  have hNsub : N ⊆ A \ X := by
    intro z hz
    have hzA := (mem_filter.mp hz).1
    have hxz := (mem_filter.mp hz).2
    have hzX : z ∉ X := by
      intro hzX
      exact (hXind (by simpa using hxX) (by simpa using hzX) hxz.ne) hxz
    exact mem_sdiff.mpr ⟨hzA, hzX⟩
  have hc := card_le_card hNsub
  omega

#print axioms rank_twelve_no_eight_six_a_induced_degree_le_two
end Erdos151.Order67
