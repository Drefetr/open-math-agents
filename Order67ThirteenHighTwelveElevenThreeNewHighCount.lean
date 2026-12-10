import Order67ThirteenHighTwelveElevenThreeNoNewHigh

/-! New high anchors in a maximum successor of an (11,3) bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
/-- A maximum successor of the bare row of an (11,3) hub selects one or two
new highs, and every new high has seven low spokes. -/
theorem rank_twelve_eleven_three_successor_new_high_count
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J) :
    let N := (J ∩ H) \ bareRow G u
    1 ≤ N.card ∧ N.card ≤ 2 ∧ ∀ x ∈ N, spokes G H x = 7 := by
  let B := bareRow G u
  let N := (J ∩ H) \ B
  have hNot := rank_twelve_eleven_three_successor_selects_new_high c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  have hNpos : 1 ≤ N.card := by
    have hn : N.Nonempty := by
      by_contra hn
      have he : N = ∅ := not_nonempty_iff_eq_empty.mp hn
      apply hNot
      exact sdiff_eq_empty_iff_subset.mp he
    exact card_pos.mpr hn
  have hChain : EnlargementChain B J 1 := .step hStep.size hStep.lost (.refl J)
  have hAdded := (enlargement_chain_bounds hChain).2.2
  have hNsub : N ⊆ J \ B := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
  have hNcap := card_le_card hNsub
  have hSat := rank_twelve_eleven_three_bare_row_successor_saturation c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep
  change 1 ≤ N.card ∧ N.card ≤ 2 ∧ ∀ x ∈ N, spokes G H x = 7
  refine ⟨hNpos, by omega, ?_⟩
  intro x hx
  exact hSat.2.2.2 x (mem_sdiff.mp hx).1

#print axioms rank_twelve_eleven_three_successor_new_high_count
end Erdos151.Order67
