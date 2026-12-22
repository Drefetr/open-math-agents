import Order67ThirteenHighElevenThreeNineSevenPure

/-! Equality rows for a missed-high terminal with three eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)

open Classical in
theorem rank_eleven_three_eights_missed_high_exact
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvu : v ≠ u)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬G.Adj v x) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ v ∈ J ∧
      (J ∩ isolates G H).card = 2 ∧ bareContacts G J u = 6 ∧ bareContacts G (J \ H) u = 6 ∧
      (∀ x ∈ J ∩ H, bareDegree G x = 9 + (7 - spokes G H x)) ∧
      ∀ x ∈ J ∩ H, spokes G H x ≠ 8 → ∀ y, G.Adj x y → Bare G x y := by
  let U := isolates G H
  obtain ⟨J,hJ,hJ11,hvJ,ht,hRet⟩ := rank_eleven_two_or_more_eights_missed_high_terminal
    c hH hAlpha (by omega : 2 ≤ (isolates G H).card) huH hu8 hvH hvu hMiss
  let S := J ∩ H
  change S.card = 5 at ht
  let d := fun x : Fin 67 => 7 - spokes G H x
  let δ := ∑ x ∈ S, d x
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have huU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hK : k ≤ 2 := by
    have hSub : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem huU,show U.card = 3 from hThree] at hh
    exact hh
  have hLoc := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hEff : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc hJ11
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hJ huH huJ hEff
  simp only [hu8,if_pos] at hMark
  change 74 + U.card + bareContacts G (J \ H) u + δ + _ + _ ≤ 5 * J.card + 26 + 1 + 2 * k at hMark
  rw [show U.card = 3 from hThree] at hMark
  have hBound := rank_eleven_raw_deficit_cap (I := J) c hH hAlpha
  change B ≤ 5 * J.card + 4 * S.card + δ at hBound
  have hEx := single_le_sum (s := univ \ J) (f := fun w => bareContacts G J w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hRetAll : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hk : k = 2 := by omega
  have hδ : δ = 3 := by omega
  have hB : B = 78 := by omega
  have huAll : bareContacts G J u = 6 := by omega
  have hSelectedHi : (∑ x ∈ S, bareDegree G x) ≥ 48 := by
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : S ⊆ J)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + _ = B at hPart
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hPart
    have hCards := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCards
    omega
  have hPoint (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + d x :=
    rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_inter.mp hx).2
  let g := fun x : Fin 67 => 9 + d x - bareDegree G x
  have hSum : (∑ x ∈ S, bareDegree G x) + (∑ x ∈ S, g x) = 48 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ x ∈ S, (9 + d x) := by
        apply sum_congr rfl
        intro x hx
        have hh := hPoint x hx
        change bareDegree G x + (9 + d x - bareDegree G x) = 9 + d x
        omega
      _ = 48 := by
        rw [sum_add_distrib,sum_const,smul_eq_mul,show S.card = 5 from ht,show (∑ x ∈ S, d x) = 3 from hδ]
  have hExact (x : Fin 67) (hx : x ∈ S) : bareDegree G x = 9 + d x := by
    have hh := single_le_sum (s := S) (f := g) (fun _ _ => Nat.zero_le _) hx
    have hp := hPoint x hx
    change 9 + d x - bareDegree G x ≤ _ at hh
    omega
  refine ⟨J,hJ,hvJ,hk,huAll,hRet,hExact,?_⟩
  intro x hx hx8
  have hxH := (mem_inter.mp hx).2
  have hxCap := c.spokesCap x hxH
  have hxDeg := (bare_degree_le_independence_number G x).trans_eq hAlpha
  have he := hExact x hx
  change bareDegree G x = 9 + (7 - spokes G H x) at he
  have hCases : spokes G H x = 5 ∨ spokes G H x = 6 ∨ spokes G H x = 7 := by omega
  rcases hCases with h5 | h6 | h7
  · exact rank_eleven_grade_eleven_pure hAlpha (by omega)
  · exact rank_eleven_ten_six_pure c hH hAlpha hxH (by omega) h6
  · exact rank_eleven_three_eights_nine_seven_pure c hH hAlpha hThree hxH (by omega) h7

#print axioms rank_eleven_three_eights_missed_high_exact
end Erdos151.Order67
