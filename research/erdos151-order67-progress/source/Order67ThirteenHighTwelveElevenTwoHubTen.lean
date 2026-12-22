import Order67ThirteenHighTwelveElevenTwoExternalTripleNoA
import Order67ThirteenHighTwelveElevenTwoLowPrivate

/-! Hub-containing near-ten exclusions for an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

open Classical in
/-- A narrow ten retaining six low leaf contacts cannot contain an (11,2) hub. -/
theorem rank_twelve_eleven_two_no_ten_width_four_retaining_six_with_hub
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (huI : u ∈ I) (hRet : 6 ≤ bareContacts G (I \ H) v) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let S := I ∩ H
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) v hStep
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hWidthJ := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_eleven_two_leaf_no_eleven_width_six_retaining_five c hH hAlpha hSpokes
      huH hu11 hu2 hvH huv hv8 hv7 hJ hJ11 (by omega) (by omega)
  by_cases hSmall : S.card ≤ 3
  · exact rank_twelve_eleven_two_no_ten_width_three_retaining_five_with_hub c hH hAlpha hSpokes
      huH hu11 hu2 hvH huv hv8 hv7 hI hI10 hSmall huI (by omega)
  · have hS4 : S.card = 4 := by change S.card ≤ 4 at hWidth; omega
    have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
    have hBWidth : (B ∩ H).card = 9 := by
      have hc := (bare_row_cut (G := G) (H := H) u).1
      change (B ∩ H).card + spokes G H u = bareDegree G u at hc
      omega
    have hOutside : (H \ B).card = 4 := by
      have hc := card_sdiff_add_card_inter H B
      rw [inter_comm H B, hBWidth, hH] at hc
      omega
    have hSsub : S ⊆ H \ B := by
      intro x hx
      have hxI := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      have hxB : x ∉ B := by
        intro hxB
        have hux := (mem_filter.mp hxB).2.1
        exact hI huI hxI hux.ne hux
      exact mem_sdiff.mpr ⟨hxH, hxB⟩
    have hSEq : S = H \ B := eq_of_subset_of_card_le hSsub (by omega)
    have hWEq : S.erase u = W := by rw [hSEq]
    have hW3 : W.card = 3 := by
      change ((H \ B).erase u).card = 3
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
    have hWsub : W ⊆ I := by
      intro x hx
      have hxS : x ∈ S := by rw [hSEq]; exact mem_of_mem_erase hx
      exact (mem_inter.mp hxS).1
    have hWind : G.IsIndepSet W := fun x hx y hy hxy hAdj => hI (hWsub hx) (hWsub hy) hxy hAdj
    have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
    have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
    have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
    change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
      markedShortage G H I v ≤ 5 * I.card + 2 * H.card + S.card at hBudget
    have hDef : spokeDeficit G H I = S.card + ∑ x ∈ S, (7 - spokes G H x) := by
      unfold spokeDeficit
      change (∑ x ∈ S, (8 - spokes G H x)) = _
      calc
        _ = ∑ x ∈ S, (1 + (7 - spokes G H x)) := by
          apply sum_congr rfl
          intro x hx
          have hs := hSpokes x (mem_inter.mp hx).2
          omega
        _ = _ := by rw [sum_add_distrib]; simp
    rw [hI10, hH, hDef] at hBudget
    have huS : u ∈ S := mem_inter.mpr ⟨huI, huH⟩
    have hDeltaSplit := sum_erase_add S (fun x => 7 - spokes G H x) huS
    rw [hWEq, hu2] at hDeltaSplit
    have hWDelta : (∑ x ∈ W, (7 - spokes G H x)) ≤ 2 := by omega
    have hWCap := rank_twelve_eleven_two_independent_external_triple_grade_le_nine c hH hAlpha hSpokes
      huH hu11 hu2 hWind hWDelta
    have hvu : Bare G v u := ⟨huv.1.symm, fun ⟨z, hvz, huz⟩ => huv.2 ⟨z, huz, hvz⟩⟩
    have hOne : 1 ≤ bareContacts G (I ∩ H) v := card_pos.mpr ⟨u, mem_filter.mpr ⟨huS, hvu⟩⟩
    have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
    have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter I H
    change (I \ H).card + S.card = I.card at hCards
    have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
    have hGradeSplit := sum_erase_add S (fun x => bareDegree G x) huS
    rw [hWEq, hu11] at hGradeSplit
    have hWUpper := sum_le_sum hWCap
    rw [sum_const, smul_eq_mul, hW3] at hWUpper
    change (∑ x ∈ W, bareDegree G x) ≤ 27 at hWUpper
    have hWEqGrade : (∑ x ∈ W, bareDegree G x) = ∑ _x ∈ W, (9 : ℕ) := by
      simp [hW3]
      omega
    have hPoint := (sum_eq_sum_iff_of_le hWCap).1 hWEqGrade
    have hSome : ∃ q ∈ W, spokes G H q = 7 := by
      by_contra! hn
      have hEach : ∀ x ∈ W, 1 ≤ 7 - spokes G H x := by
        intro x hx
        have hs := hSpokes x (mem_sdiff.mp (mem_of_mem_erase hx)).1
        have hh := hn x hx
        omega
      have hs := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, mul_one, hW3] at hs
      omega
    obtain ⟨q, hqW, hq7⟩ := hSome
    exact rank_twelve_eleven_two_independent_external_triple_no_nine_seven c hH hAlpha hSpokes
      huH hu11 hu2 hWind hWDelta hqW (hPoint q hqW) hq7

#print axioms rank_twelve_eleven_two_no_ten_width_four_retaining_six_with_hub
end Erdos151.Order67
