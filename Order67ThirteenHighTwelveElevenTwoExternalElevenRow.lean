import Order67ThirteenHighTwelveElevenTwoHubTen

/-! Grade-eleven external-high restrictions for an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- An external (11,4) high cannot have four high bare neighbors in the
(11,2) hub's bare row. -/
theorem rank_twelve_eleven_two_external_eleven_four_row_neighbors_le_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hqH : q ∈ H) (hqu : q ≠ u) (hqB : q ∉ bareRow G u)
    (hq11 : bareDegree G q = 11) (hq4 : 4 ≤ spokes G H q) :
    ((bareRow G q ∩ H) ∩ bareRow G u).card ≤ 3 := by
  let C := bareRow G q
  let S := C ∩ H
  let T := S ∩ bareRow G u
  have hC : G.IsIndepSet C := bare_row_independent q
  have hC11 : C.card = 11 := (bare_row_card q).trans hq11
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hRet : bareContacts G (C \ H) q = spokes G H q := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hLocal : OrdinaryLocal G C := retained_contacts_local_of_successor_cap hqH hC (k := 2) (by omega)
    (fun J hJ hJsize hqJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hqJ)
  have hFloor : 74 ≤ effective G C := effective_floor_at_local_eleven c.fourFree c.no14 hC hLocal hC11
  have hBudget := c.marked_budget hC (mem_sdiff.mpr ⟨hqH, hqC⟩)
  change effective G C + bareContacts G (C \ H) q + spokeDeficit G H C +
    markedShortage G H C q ≤ 5 * C.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H C = S.card + ∑ x ∈ S, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ S, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ S, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hC11, hH, hDef] at hBudget
  have hEach : ∀ x ∈ T, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxS := (mem_inter.mp hx).1
    have hxB := (mem_inter.mp hx).2
    have hxH := (mem_inter.mp hxS).2
    have hqx : Bare G q x := (mem_filter.mp (mem_inter.mp hxS).1).2
    have hux : Bare G u x := (mem_filter.mp hxB).2
    have hs := rank_twelve_eleven_two_shared_external_neighbor_deficient c hH hAlpha hSpokes
      huH hu11 hu2 hqH hqu hxH hux hqx
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hSub := sum_le_sum_of_subset_of_nonneg (s := T) (t := S)
    (f := fun x => 7 - spokes G H x) inter_subset_left (fun _ _ _ => Nat.zero_le _)
  change T.card ≤ 3
  omega

#print axioms rank_twelve_eleven_two_external_eleven_four_row_neighbors_le_three
end Erdos151.Order67
