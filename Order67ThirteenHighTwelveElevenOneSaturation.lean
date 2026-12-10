import Order67ThirteenHighTwelveElevenOne

/-! Maximum-set saturation around an (11,1) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- A maximum successor of the bare eleven-row of an (11,1) high retains
at least seven high bare neighbors of profile (8,7). -/
theorem rank_twelve_eleven_one_successor_has_seven_eight_seven_neighbors
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hLost : ((bareRow G u) \ I).card ≤ 1) :
    7 ≤ (((bareRow G u ∩ I) ∩ H).filter (fun x => spokes G H x = 7)).card ∧
    ∀ x ∈ (((bareRow G u ∩ I) ∩ H).filter (fun x => spokes G H x = 7)),
      bareDegree G x = 8 := by
  let B := bareRow G u
  let S := B ∩ H
  let T := S ∩ I
  let P := T.filter (fun x => spokes G H x = 7)
  let D := T.filter (fun x => spokes G H x ≠ 7)
  have hS10 : S.card = 10 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hCut
    omega
  change (B \ I).card ≤ 1 at hLost
  have hSLost : (S \ I).card ≤ 1 := by
    have hs : S \ I ⊆ B \ I := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hx).1).1, (mem_sdiff.mp hx).2⟩
    have h := card_le_card hs
    omega
  have hT9 : 9 ≤ T.card := by
    have h := card_sdiff_add_card_inter S I
    change (S \ I).card + T.card = S.card at h
    omega
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  have hEach : ∀ x ∈ D, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hxH : x ∈ H := (mem_inter.mp (mem_inter.mp hxT).1).2
    have hn := (mem_filter.mp hx).2
    have hs := hSpokes x hxH
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hDSub : D ⊆ I ∩ H := by
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hxS := (mem_inter.mp hxT).1
    exact mem_inter.mpr ⟨(mem_inter.mp hxT).2, (mem_inter.mp hxS).2⟩
  have hSumSub := sum_le_sum_of_subset_of_nonneg (s := D) (t := I ∩ H)
    (f := fun x => 7 - spokes G H x) hDSub (fun _ _ _ => Nat.zero_le _)
  have hPart := card_filter_add_card_filter_not (s := T) (fun x => spokes G H x = 7)
  change P.card + D.card = T.card at hPart
  have hP7 : 7 ≤ P.card := by omega
  have hEq : ((B ∩ I) ∩ H).filter (fun x => spokes G H x = 7) = P := by
    ext x
    simp [P, T, S, and_assoc, and_comm, and_left_comm]
  rw [hEq]
  refine ⟨hP7, ?_⟩
  intro x hx
  have hxT := (mem_filter.mp hx).1
  have hxS := (mem_inter.mp hxT).1
  have hxB := (mem_inter.mp hxS).1
  have hxH := (mem_inter.mp hxS).2
  have hx7 := (mem_filter.mp hx).2
  have hux : Bare G u x := (mem_filter.mp hxB).2
  have hCap := rank_twelve_eleven_one_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu1 hxH hux
  have hNo9 : bareDegree G x ≠ 9 := fun h9 =>
    rank_twelve_eleven_one_no_nine_seven_neighbor c hH hAlpha hSpokes huH hu11 hu1 hxH h9 hx7 hux
  have hHigh : 1 ≤ bareContacts G H x := by
    have hxu : Bare G x u := ⟨hux.1.symm, fun ⟨z, hxz, huz⟩ => hux.2 ⟨z, huz, hxz⟩⟩
    exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huH, hxu⟩⟩
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  omega

#print axioms rank_twelve_eleven_one_successor_has_seven_eight_seven_neighbors
end Erdos151.Order67
