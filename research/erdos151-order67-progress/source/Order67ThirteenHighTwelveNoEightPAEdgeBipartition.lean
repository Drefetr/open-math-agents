import Order67ThirteenHighTwelveNoEightPATerminalOmittedAIndependent

/-! A and grade ten force a P-A bare edge and a bipartition of A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_a_grade_ten_exists_p_a_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ q ∈ H, bareDegree G q = 10 ∧ ∃ a ∈ H,
      bareDegree G a = 9 ∧ spokes G H a = 7 ∧ Bare G a q := by
  by_contra hn
  have hNo : ∀ t ∈ H, bareDegree G t = 10 →
      ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G t x := by
    intro t ht ht10 x hx htx
    have hxH := (mem_filter.mp hx).1
    have hxType := (mem_filter.mp hx).2
    have hxt : Bare G x t := ⟨htx.1.symm, fun ⟨z, hxz, htz⟩ => htx.2 ⟨z, htz, hxz⟩⟩
    exact hn ⟨t, ht, ht10, x, hxH, hxType.1, hxType.2, hxt⟩
  exact rank_twelve_no_eight_no_p_a_edges_impossible c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7 hNo

open Classical in
theorem rank_twelve_no_eight_p_a_edge_independent_partition
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hvp : Bare G v p) :
    ∃ X : Finset (Fin 67), X ⊆ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7) ∧
      G.IsIndepSet X ∧ G.IsIndepSet ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) \ X) := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  let X := A ∩ J
  have hOind := rank_twelve_no_eight_p_a_terminal_omitted_a_independent c hH hAlpha hSpokes
    hpH hp10 hvp hvH hv9 hv7 hJ hLocal hJ11 hWidth hKeep hRet hTotal
  refine ⟨X, inter_subset_left, hJ.mono (coe_subset.mpr inter_subset_right), ?_⟩
  simpa [X, A] using hOind

#print axioms rank_twelve_no_eight_a_grade_ten_exists_p_a_edge
#print axioms rank_twelve_no_eight_p_a_edge_independent_partition
end Erdos151.Order67
