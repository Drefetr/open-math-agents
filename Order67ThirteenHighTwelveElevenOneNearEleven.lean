import Order67ThirteenHighTwelveElevenOneNearNine

/-! Refined eleven-set exclusion for the (11,1) leaf. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

open Classical in
/-- With an (11,1) hub, an independent eleven retaining four low contacts
cannot have at most five selected highs. -/
theorem rank_twelve_eleven_one_no_eleven_width_five_retaining_four
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu1 : spokes G H u = 1)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 4 ≤ bareContacts G (I \ H) v) : False := by
  let S := I ∩ H
  let B := bareRow G u
  let E := S.filter (· ∉ B)
  let D := S.filter (fun x => bareDegree G x = 11)
  have hLocal : OrdinaryLocal G I := retained_contacts_local_of_successor_cap hvH hI (k := 2) (by omega)
    (fun J hJ hJsize hvJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hvJ)
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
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
  rw [hI11, hH, hDef] at hBudget
  have hDelta : (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 := by omega
  have huI : u ∉ I := by
    intro huI
    have huS : u ∈ S := mem_inter.mpr ⟨huI, huH⟩
    have ht := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) huS
    omega
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBWidth : (B ∩ H).card = 10 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 3 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBWidth, hH] at hc
    omega
  have hE2 : E.card ≤ 2 := by
    have hs : E ⊆ (H \ B).erase u := by
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hxB := (mem_filter.mp hx).2
      have hxu : x ≠ u := fun e => huI (e ▸ (mem_inter.mp hxS).1)
      exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨(mem_inter.mp hxS).2, hxB⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside] at hc
    omega
  have hD1 : D.card ≤ 1 := by
    have hEach : ∀ x ∈ D, 3 ≤ 7 - spokes G H x := by
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hx11 := (mem_filter.mp hx).2
      have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes (mem_inter.mp hxS).2 hx11
      omega
    have hs := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at hs
    have hSub := sum_le_sum_of_subset_of_nonneg (s := D) (t := S)
      (f := fun x => 7 - spokes G H x) (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    omega
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  by_cases hEmpty : E = ∅
  · have hSelected : I ∩ H ⊆ bareRow G u := by
      intro x hx
      by_contra hn
      have hxE : x ∈ E := mem_filter.mpr ⟨hx, hn⟩
      rw [hEmpty] at hxE
      simp at hxE
    exact rank_twelve_eleven_one_no_local_eleven_width_six_from_row c hH hSpokes hu11 hu1
      hI hLocal hI11 (by omega) hSelected
  · obtain ⟨q, hqE⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hqS := (mem_filter.mp hqE).1
    have hqB := (mem_filter.mp hqE).2
    have hqI := (mem_inter.mp hqS).1
    have hqH := (mem_inter.mp hqS).2
    have hEach : ∀ x ∈ S, bareDegree G x ≤
        8 + (if x ∉ B then 2 else 0) + (if bareDegree G x = 11 then 1 else 0) := by
      intro x hx
      have hCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2
      by_cases hxB : x ∈ B
      · have hux : Bare G u x := (mem_filter.mp hxB).2
        have hb := rank_twelve_eleven_one_row_grade_le_eight_with_external_high c hH hAlpha hSpokes
          huH hu11 hu1 hI hqI hqH hqB (mem_inter.mp hx).1 (mem_inter.mp hx).2 hux
        simp only [hxB, not_true_eq_false, ite_false, add_zero]
        omega
      · simp only [if_pos hxB]
        split <;> omega
    have hSum := sum_le_sum hEach
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, ← sum_filter] at hSum
    simp only [sum_const, smul_eq_mul] at hSum
    change (∑ x ∈ S, bareDegree G x) ≤ S.card * 8 + E.card * 2 + D.card * 1 at hSum
    have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter I H
    change (I \ H).card + S.card = I.card at hCards
    rw [hI11] at hCards
    have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
    change S.card ≤ 5 at hWidth
    omega

#print axioms rank_twelve_eleven_one_no_eleven_width_five_retaining_four
end Erdos151.Order67
