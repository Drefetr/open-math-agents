import Order67ThirteenHighTwelveNoEightSixAHighTwoContacts

/-! The six A highs have exactly six distinct high neighbors, all D. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
noncomputable def sixAHighNeighbors (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  H.filter (fun z => 0 < bareContacts G (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)) z)

open Classical in
theorem rank_twelve_no_eight_six_a_six_high_neighbors
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 6) :
    (sixAHighNeighbors G H).card = 6 ∧
    (∀ z ∈ sixAHighNeighbors G H, bareDegree G z = 9 ∧ spokes G H z = 6) := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let D := sixAHighNeighbors G H
  have hArows : ∀ v ∈ A, bareContacts G H v = 2 := by
    intro v hv
    have hvType := (mem_filter.mp hv).2
    have hc := (bare_row_cut (G := G) (H := H) v).1
    have he : bareContacts G H v = (bareRow G v ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext x; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hSum : (∑ v ∈ A, bareContacts G H v) = 12 := by
    rw [sum_congr rfl hArows, sum_const, smul_eq_mul]
    change A.card = 6 at hA6
    omega
  have hCross := sum_bareContacts_comm (G := G) A H
  have hAt : ∀ z ∈ D, bareContacts G A z = 2 ∧ bareDegree G z = 9 ∧ spokes G H z = 6 := by
    intro z hz
    have hzH := (mem_filter.mp hz).1
    have hzPos := (mem_filter.mp hz).2
    have hNon : (A.filter (Bare G z)).Nonempty := card_pos.mp hzPos
    obtain ⟨v, hv⟩ := hNon
    have hvA := (mem_filter.mp hv).1
    have hzv := (mem_filter.mp hv).2
    have hvz : Bare G v z := ⟨hzv.1.symm, fun ⟨t, hvt, hzt⟩ => hzv.2 ⟨t, hzt, hvt⟩⟩
    have hvH := (mem_filter.mp hvA).1
    have ht := (mem_filter.mp hvA).2
    have hc := rank_twelve_no_eight_six_a_high_contact_exactly_two c hH hAlpha hSpokes hA6 hvH ht.1 ht.2 hzH hvz
    have hD := rank_twelve_no_eight_six_a_high_neighbors_are_d c hH hAlpha hSpokes hA6 hvH ht.1 ht.2
      z (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvz⟩, hzH⟩)
    exact ⟨hc, hD⟩
  have hSumD : (∑ z ∈ D, bareContacts G A z) = 12 := by
    have he : (∑ z ∈ D, bareContacts G A z) = ∑ z ∈ H, bareContacts G A z := by
      unfold D sixAHighNeighbors
      rw [sum_filter]
      apply sum_congr rfl
      intro z hz
      change (if 0 < bareContacts G A z then bareContacts G A z else 0) = bareContacts G A z
      split <;> omega
    omega
  have hD6 : D.card = 6 := by
    have he : (∑ z ∈ D, bareContacts G A z) = 2 * D.card := by
      rw [sum_congr rfl (fun z hz => (hAt z hz).1), sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  exact ⟨hD6, fun z hz => (hAt z hz).2⟩

#print axioms rank_twelve_no_eight_six_a_six_high_neighbors
end Erdos151.Order67
