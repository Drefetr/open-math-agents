import Order67ThirteenHighTwelveElevenTwoNearEleven

/-! External grade-eleven restriction at an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)
open Classical in
/-- An external grade-eleven high with four low spokes has a high bare
neighbor outside the (11,2) hub's bare row. -/
theorem rank_twelve_eleven_two_external_eleven_four_requires_external_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hqH : q ∈ H) (hqu : q ≠ u) (hqB : q ∉ bareRow G u)
    (hq11 : bareDegree G q = 11) (hqLow : 4 ≤ spokes G H q)
    (hSelected : bareRow G q ∩ H ⊆ bareRow G u) : False := by
  let C := bareRow G q
  let S := C ∩ H
  have hC : G.IsIndepSet C := TwelveHighUpper.bare_row_independent q
  have hC11 : C.card = 11 := (TwelveHighUpper.bare_row_card q).trans hq11
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) q).1
  change S.card + spokes G H q = bareDegree G q at hCut
  have hRet : bareContacts G (C \ H) q = spokes G H q := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hEach : ∀ x ∈ S, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hqx : Bare G q x := (mem_filter.mp (mem_inter.mp hx).1).2
    have hux : Bare G u x := (mem_filter.mp (hSelected hx)).2
    have hs := rank_twelve_eleven_two_shared_external_neighbor_deficient c hH hAlpha hSpokes
      huH hu11 hu2 hqH hqu hxH hux hqx
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hLocal : OrdinaryLocal G C := retained_contacts_local_of_successor_cap hqH hC (k := 2) (by omega)
    (fun J hJ hJsize hqJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hqJ)
  have hFloor : 74 ≤ effective G C := effective_floor_at_local_eleven c.fourFree c.no14 hC hLocal hC11
  have hCap := rank_twelve_eleven_two_row_marked_deficit_cap c hH hSpokes hu11 hu2 hqH hqC hqB hC hSelected
  change effective G C + bareContacts G (C \ H) q + (∑ x ∈ S, (7 - spokes G H x)) ≤
    5 * C.card + 2 * S.card + 8 at hCap
  omega


#print axioms rank_twelve_eleven_two_external_eleven_four_requires_external_neighbor
end Erdos151.Order67
