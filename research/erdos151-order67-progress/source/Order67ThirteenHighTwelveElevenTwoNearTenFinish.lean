import Order67ThirteenHighTwelveElevenTwoNearTenTripleGeneral
import Order67ThirteenHighTwelveElevenTwoHubTen
import Order67ThirteenHighTwelveElevenTwoNearTenTriple

/-! Complete near-ten exclusion for the (11,2) leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (low_contacts_drop_at_most_one)

open Classical in
/-- No independent ten of width at most four retains six low bare neighbors of
the (8,7) leaf of an (11,2) hub. -/
theorem rank_twelve_eleven_two_leaf_no_ten_width_four_retaining_six
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hRet : 6 ≤ bareContacts G (I \ H) v) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let S := I ∩ H
  let E := S.filter (· ∉ B)
  let R := S ∩ B
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBW : (B ∩ H).card = 9 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 4 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBW, hH] at hc
    omega
  have hW3 : W.card = 3 := by
    change ((H \ B).erase u).card = 3
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hDrop := low_contacts_drop_at_most_one (H := H) v hStep
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hWidthJ := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_eleven_two_leaf_no_eleven_width_six_retaining_five c hH hAlpha hSpokes
      huH hu11 hu2 hvH huv hv8 hv7 hJ hJ11 (by omega) (by omega)
  have huI : u ∉ I := fun huI => rank_twelve_eleven_two_no_ten_width_four_retaining_six_with_hub
    c hH hAlpha hSpokes huH hu11 hu2 hvH huv hv8 hv7 hI hI10 hWidth huI hRet
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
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
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_filter.mp (mem_inter.mp hx).2).2⟩
    exact card_le_card hs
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
  have hDelta : (∑ x ∈ S, (7 - spokes G H x)) ≤ 7 := by omega
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hEx := add_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    (mem_sdiff.mpr ⟨mem_univ _, huI⟩) huv.1.ne.symm
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  rw [hI10] at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  change S.card ≤ 4 at hWidth
  by_cases hFew : E.card ≤ 1
  · by_cases hFour : S.card = 4
    · have hEach : ∀ x ∈ S, bareDegree G x ≤ 9 + (if x ∉ B then 1 else 0) := by
        intro x hx
        have hxI := (mem_inter.mp hx).1
        have hxH := (mem_inter.mp hx).2
        by_cases hxB : x ∈ B
        · have hb := rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes
            huH hu11 hu2 hxH (mem_filter.mp hxB).2
          simpa [hxB] using hb
        · have hb := rank_twelve_eleven_two_near_ten_external_grade_le_ten c hH hAlpha hSpokes
            huH hu11 hu2 hxI hxH hxB hvH huv hv8 hv7 hI hFour huI hvI
          simp only [if_pos hxB]
          omega
      have hs := sum_le_sum hEach
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hs
      simp only [sum_const, smul_eq_mul, mul_one] at hs
      change (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + E.card at hs
      omega
    · have hThree : S.card ≤ 3 := by omega
      have hEach : ∀ x ∈ S, bareDegree G x ≤ 9 + (if x ∉ B then 2 else 0) := by
        intro x hx
        have hxH := (mem_inter.mp hx).2
        by_cases hxB : x ∈ B
        · have hb := rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes
            huH hu11 hu2 hxH (mem_filter.mp hxB).2
          simpa [hxB] using hb
        · have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
          simp only [if_pos hxB]
          omega
      have hs := sum_le_sum hEach
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hs
      simp only [sum_const, smul_eq_mul] at hs
      change (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + E.card * 2 at hs
      omega
  · obtain ⟨q, hqE, r, hrE, hqr⟩ := one_lt_card.mp (show 1 < E.card by omega)
    have hqS := (mem_filter.mp hqE).1
    have hqB := (mem_filter.mp hqE).2
    have hrS := (mem_filter.mp hrE).1
    have hrB := (mem_filter.mp hrE).2
    have hRow : ∀ x ∈ R, bareDegree G x ≤ 8 := by
      intro x hx
      have hxS := (mem_inter.mp hx).1
      have hxB := (mem_inter.mp hx).2
      exact rank_twelve_eleven_two_row_grade_le_eight_with_two_external_highs c hH hAlpha hSpokes
        huH hu11 hu2 hI (mem_inter.mp hqS).1 (mem_inter.mp hqS).2 hqB
        (mem_inter.mp hrS).1 (mem_inter.mp hrS).2 hrB hqr
        (mem_inter.mp hxS).1 (mem_inter.mp hxS).2 (mem_filter.mp hxB).2
    have hHighSplit := sum_sdiff (f := fun x => bareDegree G x) (show S ∩ B ⊆ S from inter_subset_left)
    have hSE : S \ (S ∩ B) = E := by ext x; simp [E]
    rw [hSE] at hHighSplit
    change (∑ x ∈ E, bareDegree G x) + (∑ x ∈ R, bareDegree G x) = _ at hHighSplit
    have hRowSum := sum_le_sum hRow
    rw [sum_const, smul_eq_mul] at hRowSum
    by_cases hAll : E.card = 3
    · have hEW : E = W := eq_of_subset_of_card_le hEsub (by omega)
      have hWsub : W ⊆ I := by
        intro x hx
        have hxE : x ∈ E := hEW.symm ▸ hx
        exact (mem_inter.mp (mem_filter.mp hxE).1).1
      have hWind : G.IsIndepSet W := fun x hx y hy hxy hAdj => hI (hWsub hx) (hWsub hy) hxy hAdj
      have hWsubS : W ⊆ S := fun x hx => (mem_filter.mp (hEW.symm ▸ hx)).1
      have hWDelta0 := sum_le_sum_of_subset_of_nonneg (s := W) (t := S)
        (f := fun x => 7 - spokes G H x) hWsubS (fun _ _ _ => Nat.zero_le _)
      have hWDelta : (∑ x ∈ W, (7 - spokes G H x)) ≤ 7 := by omega
      by_cases hFour : S.card = 4
      · have hWGrade : ∀ x ∈ W, bareDegree G x ≤ 10 := by
          intro x hx
          have hxS := hWsubS hx
          have hxB := (mem_sdiff.mp (mem_of_mem_erase hx)).2
          exact rank_twelve_eleven_two_near_ten_external_grade_le_ten c hH hAlpha hSpokes
            huH hu11 hu2 (mem_inter.mp hxS).1 (mem_inter.mp hxS).2 hxB hvH huv hv8 hv7 hI hFour huI hvI
        have hs := rank_twelve_eleven_two_independent_external_triple_grade_sum_le_twenty_eight c hH hAlpha hSpokes
          huH hu11 hu2 hWind hWDelta hWGrade
        change (∑ x ∈ W, bareDegree G x) ≤ 28 at hs
        rw [hEW] at hHighSplit
        omega
      · have hThree : S.card ≤ 3 := by omega
        have hs := rank_twelve_eleven_two_independent_external_triple_grade_sum_le_thirty_one c hH hAlpha hSpokes
          huH hu11 hu2 hWind hWDelta
        change (∑ x ∈ W, bareDegree G x) ≤ 31 at hs
        rw [hEW] at hHighSplit
        omega
    · have hE2 : E.card = 2 := by omega
      by_cases hFour : S.card = 4
      · have hExt : ∀ x ∈ E, bareDegree G x ≤ 10 := by
          intro x hx
          have hxS := (mem_filter.mp hx).1
          exact rank_twelve_eleven_two_near_ten_external_grade_le_ten c hH hAlpha hSpokes
            huH hu11 hu2 (mem_inter.mp hxS).1 (mem_inter.mp hxS).2 (mem_filter.mp hx).2
            hvH huv hv8 hv7 hI hFour huI hvI
        have hs := sum_le_sum hExt
        rw [sum_const, smul_eq_mul, hE2] at hs
        omega
      · have hThree : S.card ≤ 3 := by omega
        have hExt : ∀ x ∈ E, bareDegree G x ≤ 11 := by
          intro x hx
          exact rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes
            (mem_inter.mp (mem_filter.mp hx).1).2
        have hs := sum_le_sum hExt
        rw [sum_const, smul_eq_mul, hE2] at hs
        omega

#print axioms rank_twelve_eleven_two_leaf_no_ten_width_four_retaining_six
end Erdos151.Order67
