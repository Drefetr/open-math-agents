import Order67ThirteenHighTwelveElevenTwoExternalTripleCapThree

/-! Narrow eleven-set exclusions at an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
/-- An (11,2) hub and its (8,7) leaf exclude an independent eleven with at
most six highs retaining five low bare contacts to the leaf. -/
theorem rank_twelve_eleven_two_leaf_no_eleven_width_five_retaining_four
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 5)
    (hRet : 4 ≤ bareContacts G (I \ H) v) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let S := I ∩ H
  let E := S.filter (· ∉ B)
  let R := S ∩ B
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hB : G.IsIndepSet B := bare_row_independent u
  have hBWidth : (B ∩ H).card = 9 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 4 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBWidth, hH] at hc
    omega
  have hW3 : W.card = 3 := by
    change ((H \ B).erase u).card = 3
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal : OrdinaryLocal G I := retained_contacts_local_of_successor_cap hvH hI (k := 2) (by omega)
    (fun J hJ hJsize hvJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hvJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
  change effective G I + bareContacts G (I \ H) v + ManyHigh.spokeDeficit G H I +
    ManyHigh.markedShortage G H I v ≤ 5 * I.card + 2 * H.card + S.card at hBudget
  have hDef : ManyHigh.spokeDeficit G H I = S.card + ∑ x ∈ S, (7 - spokes G H x) := by
    unfold ManyHigh.spokeDeficit
    change (∑ x ∈ S, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ S, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI11, hH, hDef] at hBudget
  have hDelta : (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 := by omega
  have huI : u ∉ I := by
    intro huI
    have ht := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huI, huH⟩)
    omega

  have hEsub : E ⊆ W := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hxB := (mem_filter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ (mem_inter.mp hxS).1)
    exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxB⟩⟩
  have hE3 : E.card ≤ 3 := (card_le_card hEsub).trans (by omega)
  have hPartHigh : E.card + R.card = S.card := by
    have hc := card_sdiff_add_card_inter S B
    have he : S \ B = E := by ext x; simp [E]
    rw [he] at hc
    exact hc
  have hCenterU : R.card ≤ bareContacts G I u := by
    have hs : R ⊆ I.filter (Bare G u) := by
      intro x hx
      have hxS := (mem_inter.mp hx).1
      have hxB := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨(mem_inter.mp hxS).1, (mem_filter.mp hxB).2⟩
    exact card_le_card hs
  have hEx := add_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    (mem_sdiff.mpr ⟨mem_univ _, huI⟩) huv.1.ne.symm
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  change S.card ≤ 5 at hWidth
  rw [hI11] at hCards
  by_cases hE3eq : E.card = 3
  · have hEW : E = W := eq_of_subset_of_card_le hEsub (by omega)
    have hWsub : W ⊆ I := by
      intro x hx
      have hxE : x ∈ E := hEW.symm ▸ hx
      exact (mem_inter.mp (mem_filter.mp hxE).1).1
    have hWind : G.IsIndepSet W := fun x hx y hy hxy hAdj => hI (hWsub hx) (hWsub hy) hxy hAdj
    have hWsubS : W ⊆ S := by
      intro x hx
      exact (mem_filter.mp (hEW.symm ▸ hx)).1
    have hWDelta := sum_le_sum_of_subset_of_nonneg (s := W) (t := S)
      (f := fun x => 7 - spokes G H x) hWsubS (fun _ _ _ => Nat.zero_le _)
    have hWD : (∑ x ∈ W, (7 - spokes G H x)) ≤ 3 := by omega
    have hWCap := rank_twelve_eleven_two_independent_external_triple_deficit_three_grade_le_nine c hH hAlpha hSpokes
      huH hu11 hu2 hWind hWD
    have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (if x ∉ B then 1 else 0) := by
      intro x hx
      have hxI := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      by_cases hxB : x ∈ B
      · have hSub : H.filter (Bare G x) ⊆ {u} := by
          intro y hy
          have hyH := (mem_filter.mp hy).1
          have hxy := (mem_filter.mp hy).2.1
          by_cases hyu : y = u
          · simpa [hyu]
          · by_cases hyB : y ∈ B
            · exact (hB hxB hyB hxy.ne hxy).elim
            · have hyW : y ∈ W := mem_erase.mpr ⟨hyu, mem_sdiff.mpr ⟨hyH, hyB⟩⟩
              exact (hI hxI (hWsub hyW) hxy.ne hxy).elim
        have hHigh := card_le_card hSub
        change bareContacts G H x ≤ 1 at hHigh
        have hCut := (bare_row_cut (G := G) (H := H) x).1
        have hCut2 := (bare_row_cut (G := G) (H := H) x).2
        change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
        change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
        have hs := hSpokes x hxH
        simp only [hxB, not_true_eq_false, ite_false, add_zero]
        omega
      · have hxW : x ∈ W := hEsub (mem_filter.mpr ⟨hx, hxB⟩)
        have hb := hWCap x hxW
        simp only [if_pos hxB]
        omega
    have hSum := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hSum
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    change (∑ x ∈ S, bareDegree G x) ≤ S.card * 8 + E.card at hSum
    omega
  · have hE2 : E.card ≤ 2 := by omega
    have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (7 - spokes G H x) + (if x ∉ B then 1 else 0) := by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hs := hSpokes x hxH
      by_cases hxB : x ∈ B
      · have hux : Bare G u x := (mem_filter.mp hxB).2
        have hb := rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2 hxH hux
        have hn : ¬ (bareDegree G x = 9 ∧ spokes G H x = 7) := by
          rintro ⟨hb9, hs7⟩
          exact rank_twelve_eleven_two_no_nine_seven_neighbor c hH hAlpha hSpokes huH hu11 hu2 hxH hux hb9 hs7
        simp only [hxB, not_true_eq_false, ite_false, add_zero]
        omega
      · have hb := rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes hxH
        simp only [if_pos hxB]
        omega
    have hSum := sum_le_sum hEach
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hSum
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    change (∑ x ∈ S, bareDegree G x) ≤ S.card * 8 + (∑ x ∈ S, (7 - spokes G H x)) + E.card at hSum
    omega

#print axioms rank_twelve_eleven_two_leaf_no_eleven_width_five_retaining_four
end Erdos151.Order67
