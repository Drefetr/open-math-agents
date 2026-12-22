import Order67ThirteenHighElevenZeroSixSpokeNinePure

/-! The grade-ten bare row permits only three units of six-spoke deficit. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)

open Classical in
theorem rank_eleven_six_spoke_ten_row_deficit
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) :
    (∑ x ∈ bareRow G u ∩ H, (6 - spokes G H x)) ≤ 3 := by
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hLow : (A \ H).card = spokes G H u := by
    have h := card_sdiff_add_card_inter A H
    omega
  have hBare : bareContacts G (A \ H) u = spokes G H u := by
    change ((A \ H).filter (Bare G u)).card = _
    rw [(filter_eq_self (s := A \ H)).mpr (fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).2),hLow]
  have hLoc := (rank_eleven_six_spoke_ten_row_local_pure c hH hAlpha hSp hu hu10).1
  have hf : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hA hLoc hA10
  have hd := rank_eleven_six_spoke_deficit (I := A) hSp
  have hCap := c.marked_budget hA (mem_sdiff.mpr ⟨hu,huA⟩)
  change spokeDeficit G H A = 2 * (A ∩ H).card + _ at hd
  change (∑ x ∈ A ∩ H, (6 - spokes G H x)) ≤ 3
  omega

open Classical in
theorem rank_eleven_six_spoke_ten_five_has_grade_ten_neighbor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) (hu5 : spokes G H u = 5) :
    ∃ x ∈ bareRow G u ∩ H, 10 ≤ bareDegree G x := by
  by_contra! hn
  let A := bareRow G u
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA10 : A.card = 10 := (TwelveHighUpper.bare_row_card u).trans hu10
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hCard := card_sdiff_add_card_inter A H
  have hHi := sum_le_sum (s := A ∩ H) (f := bareDegree G) (g := fun _ => 9) (fun x hx => by have := hn x hx; omega)
  rw [sum_const,smul_eq_mul] at hHi
  have hB := c.raw_partition_bound A
  have hLoc := (rank_eleven_six_spoke_ten_row_local_pure c hH hAlpha hSp hu hu10).1
  have hf : 63 ≤ effective G A := effective_floor_at_local_ten c.fourFree c.no14 hA hLoc hA10
  have hb : bareContacts G A u = 10 := by
    change (A.filter (Bare G u)).card = 10
    rw [(filter_eq_self (s := A)).mpr (fun x hx => (mem_filter.mp hx).2),hA10]
  have hEx := single_le_sum (s := univ \ A) (f := fun x => bareContacts G A x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huA⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hA
  change (∑ x ∈ A, bareDegree G x) = effective G A + _ at hRaw
  omega

#print axioms rank_eleven_six_spoke_ten_row_deficit
#print axioms rank_eleven_six_spoke_ten_five_has_grade_ten_neighbor
end Erdos151.Order67
