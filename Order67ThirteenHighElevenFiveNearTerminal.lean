import Order67ThirteenHighElevenFiveResidualProfile
import Order67ThirteenHighElevenIsolatedBudget

/-! No local near-spoke terminal at independence eleven with exactly five hubs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_five_eights_no_near_terminal
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (isolates G H).card = 5) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hLoc : OrdinaryLocal G J)
    (hn : 9 ≤ J.card) (hRet : 16 ≤ J.card + bareContacts G (J \ H) u)
    (hWidth : (J ∩ H).card + 16 ≤ 2 * J.card) : False := by
  let A := isolates G H
  let S := J ∩ H
  let V := J ∩ A
  let T := S \ V
  let r := bareContacts G (J \ H) u
  let B := ∑ x ∈ J, bareDegree G x
  have hIso (x : Fin 67) (hx : x ∈ A) (y : Fin 67) (hy : y ∈ H) : ¬ G.Adj x y :=
    rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp hx).1 (mem_filter.mp hx).2 hy
  have hN11 := hJ.card_le_indepNum.trans_eq hAlpha
  change 16 ≤ J.card + r at hRet
  have hr : 0 < r := by omega
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ hr
  have hMarked := rank_eleven_isolated_marked_budget c hH hIso hJ
    (mem_sdiff.mpr ⟨(mem_filter.mp hu).1,huJ⟩)
  rw [if_pos hu,hMany] at hMarked
  change effective G J + r + sevenDeficit G H J + 10 ≤ 5 * J.card + 26 + 3 * V.card + 2 at hMarked
  have hVS : V ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hCard := card_sdiff_add_card_eq_card hVS
  change T.card + V.card = S.card at hCard
  have hSplit := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hSplit
  have hLow := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLow
  have hV := sum_le_sum (s := V) (g := fun _ => 8)
    (fun x hx => le_of_eq (rank_eleven_five_eights_grade_eight c hH hAlpha hMany
      (mem_filter.mp (mem_inter.mp hx).2).1 (mem_filter.mp (mem_inter.mp hx).2).2))
  rw [sum_const,smul_eq_mul] at hV
  have hTGrade (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 9 := by
    have ⟨hxS,hxV⟩ := mem_sdiff.mp hx
    have ⟨hxJ,hxH⟩ := mem_inter.mp hxS
    exact (rank_eleven_five_eights_nonisolated_grade_cap c hH hAlpha hMany hxH
      (fun h => hxV (mem_inter.mpr ⟨hxJ,h⟩))).1
  have hT := sum_le_sum (s := T) (g := fun _ => 9) hTGrade
  rw [sum_const,smul_eq_mul] at hT
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  have he : J \ (J ∩ H) = J \ H := by ext x; simp
  rw [he] at hSum
  have hSum' := sum_sdiff (f := bareDegree G) hVS
  change (∑ x ∈ T, bareDegree G x) + (∑ x ∈ V, bareDegree G x) = ∑ x ∈ J ∩ H, bareDegree G x at hSum'
  have hRawCap : B + V.card ≤ 5 * J.card + 4 * S.card := by
    change (∑ x ∈ J, bareDegree G x) + V.card ≤ _
    omega
  have hCenter : effective G J + (r - 2) ≤ B := by
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
    have hMono : r ≤ bareContacts G J u := card_le_card (filter_subset_filter _ sdiff_subset)
    have hh := bareDegree_sum_eq_effective_add_excess hJ
    change B = effective G J + ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hh
    omega
  change S.card + 16 ≤ 2 * J.card at hWidth
  have hSizes : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hSizes with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    have hV2 : V.card = 2 := by omega
    have hD0 : sevenDeficit G H J = 0 := by omega
    have hT8 (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 8 := by
      obtain ⟨hxS,hxV⟩ := mem_sdiff.mp hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
      have hD := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
        (fun _ _ => Nat.zero_le _) hxS
      change 7 - spokes G H x ≤ sevenDeficit G H J at hD
      have hs := c.spokesCap x hxH
      have hs8 : spokes G H x ≠ 8 := fun he => hxV (mem_inter.mpr ⟨hxJ,mem_filter.mpr ⟨hxH,he⟩⟩)
      exact rank_eleven_five_eights_seven_spoke_bare_degree_le_eight c hH hAlpha hMany hxH (by omega)
    have hTsum := sum_le_sum (s := T) (g := fun _ => 8) hT8
    rw [sum_const,smul_eq_mul] at hTsum
    change effective G J + (r - 2) ≤ ∑ x ∈ J, bareDegree G x at hCenter
    omega

#print axioms rank_eleven_five_eights_no_near_terminal
end Erdos151.Order67
