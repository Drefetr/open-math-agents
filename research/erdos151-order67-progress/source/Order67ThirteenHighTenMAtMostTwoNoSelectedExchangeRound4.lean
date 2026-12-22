import Order67ThirteenHighTenMAtMostTwoNoSelectedBudgetRound4
/-! Maximum-set exchange constraints for a second independent terminal. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)}
open Classical in
/-- Every independent collection outside a maximum independent set has at least
as many ordinary neighbours in that set as it has vertices. -/
theorem thirteen_ten_maximum_exchange_hall_round4
    (hAlpha : G.indepNum = 10) {K U : Finset (Fin 67)}
    (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hU : G.IsIndepSet U) (hUK : Disjoint U K) :
    U.card ≤ (K.filter (fun a => ∃ x ∈ U, G.Adj x a)).card := by
  let N := K.filter (fun a => ∃ x ∈ U, G.Adj x a)
  let W := (K \ N) ∪ U
  have hNsub : N ⊆ K := filter_subset _ _
  have hWU : G.IsIndepSet W := by
    intro a ha b hb hne hab
    rcases mem_union.mp ha with haK | haU
    · rcases mem_union.mp hb with hbK | hbU
      · exact hK (mem_sdiff.mp haK).1 (mem_sdiff.mp hbK).1 hne hab
      · have haNot := (mem_sdiff.mp haK).2
        apply haNot
        exact mem_filter.mpr ⟨(mem_sdiff.mp haK).1, ⟨b, hbU, hab.symm⟩⟩
    · rcases mem_union.mp hb with hbK | hbU
      · have hbNot := (mem_sdiff.mp hbK).2
        apply hbNot
        exact mem_filter.mpr ⟨(mem_sdiff.mp hbK).1, ⟨a, haU, hab⟩⟩
      · exact hU haU hbU hne hab
  have hdis : Disjoint (K \ N) U := by
    apply Finset.disjoint_left.mpr
    intro x hx hxU
    exact (Finset.disjoint_left.mp hUK) hxU (mem_sdiff.mp hx).1
  have hWcard : W.card = (K \ N).card + U.card := card_union_of_disjoint hdis
  have hParts := card_sdiff_add_card_inter K N
  rw [inter_eq_right.mpr hNsub] at hParts
  have hMax : W.card ≤ 10 := by
    have h := hWU.card_le_indepNum
    omega
  change U.card ≤ N.card
  omega

open Classical in
/-- For any two independent ten-sets, the ordinary neighbourhood in the first
set of every subcollection of the second set's entrants has sufficient size. -/
theorem thirteen_ten_terminal_entrants_exchange_round4
    (hAlpha : G.indepNum = 10) {K J U : Finset (Fin 67)}
    (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hJ : G.IsIndepSet J) (hU : U ⊆ J \ K) :
    U.card ≤ (K.filter (fun a => ∃ x ∈ U, G.Adj x a)).card := by
  have hUind : G.IsIndepSet U := by
    intro a ha b hb hne hab
    exact hJ (mem_sdiff.mp (hU ha)).1 (mem_sdiff.mp (hU hb)).1 hne hab
  have hDis : Disjoint U K := by
    apply Finset.disjoint_left.mpr
    intro x hx hxK
    exact (mem_sdiff.mp (hU hx)).2 hxK
  exact thirteen_ten_maximum_exchange_hall_round4 hAlpha hK hK10 hUind hDis
open Classical in
/-- The Hall neighbours lie in the old set's lost vertices: shared vertices
cannot meet the new independent set. -/
theorem thirteen_ten_terminal_entrants_lost_exchange_round4
    (hAlpha : G.indepNum = 10) {K J U : Finset (Fin 67)}
    (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hJ : G.IsIndepSet J) (hU : U ⊆ J \ K) :
    U.card ≤ ((K \ J).filter (fun a => ∃ x ∈ U, G.Adj x a)).card := by
  have h := thirteen_ten_terminal_entrants_exchange_round4 hAlpha hK hK10 hJ hU
  have hEq : K.filter (fun a => ∃ x ∈ U, G.Adj x a) =
      (K \ J).filter (fun a => ∃ x ∈ U, G.Adj x a) := by
    ext a
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨haK, x, hxU, hxa⟩
      have haJ : a ∉ J := by
        intro haJ
        have hxJ := (mem_sdiff.mp (hU hxU)).1
        exact hJ hxJ haJ hxa.ne hxa
      exact ⟨⟨haK, haJ⟩, x, hxU, hxa⟩
    · rintro ⟨⟨haK, _⟩, x, hxU, hxa⟩
      exact ⟨haK, x, hxU, hxa⟩
  simpa [hEq] using h
#print axioms thirteen_ten_terminal_entrants_lost_exchange_round4
#print axioms thirteen_ten_maximum_exchange_hall_round4
#print axioms thirteen_ten_terminal_entrants_exchange_round4
end
end Erdos151.Order67.ElevenHighThirteen
