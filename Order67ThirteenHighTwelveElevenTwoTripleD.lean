import Order67ThirteenHighTwelveElevenTwoTriple

/-! Excluding (10,6) from the external triple of an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- An independent external triple with deficit at most two cannot contain a
(10,6) high next to an (11,2) hub. -/
theorem rank_twelve_eleven_two_external_triple_no_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hWind : G.IsIndepSet ((H \ bareRow G u).erase u))
    (hDelta : (∑ x ∈ (H \ bareRow G u).erase u, (7 - spokes G H x)) ≤ 2)
    (hqW : q ∈ (H \ bareRow G u).erase u)
    (hq10 : bareDegree G q = 10) (hq6 : spokes G H q = 6) : False := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let C := bareRow G q
  let S := C ∩ H
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
  have hqB := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
  have hqu : q ≠ u := ne_of_mem_erase hqW
  have hSsub : S ⊆ B := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hqx := (mem_filter.mp hxC).2
    by_contra hxB
    by_cases hxu : x = u
    · subst x
      exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqx.1.symm, fun ⟨z, huz, hqz⟩ => hqx.2 ⟨z, hqz, huz⟩⟩⟩)
    · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
      exact hWind hqW hxW hqx.1.ne hqx.1
  have hC : G.IsIndepSet C := bare_row_independent q
  have hC10 : C.card = 10 := (bare_row_card q).trans hq10
  have hqC : q ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS4 : S.card = 4 := by
    have hCut := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hCut
    omega
  have hRet : bareContacts G (C \ H) q = 6 := by
    have he : bareContacts G (C \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C q = 10 := by
    change (C.filter (Bare G q)).card = 10
    have he : C.filter (Bare G q) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hNotLocal : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hFloor : 63 ≤ effective G C := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal hC10
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := C) (r := 9) (by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hux : Bare G u x := (mem_filter.mp (hSsub hx)).2
      exact rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2 hxH hux)
    have hCards := card_sdiff_add_card_inter C H
    have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqC⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
    change (C \ H).card + S.card = C.card at hCards
    change (∑ x ∈ C, bareDegree G x) ≤ 5 * (C \ H).card + 9 * S.card at hUpper
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hJ11 : J.card = 11 := by rw [hStep.size, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) q hStep
  simp only [sdiff_empty] at hAllDrop
  have hJRet : 5 ≤ bareContacts G (J \ H) q := by omega
  have hJAll : 9 ≤ bareContacts G J q := by omega
  have hChain : EnlargementChain C J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  change (C ∩ H).card = 4 at hS4
  obtain ⟨hTypes, hCount⟩ := rank_twelve_eleven_six_highs_terminal_types c hH hAlpha hSpokes
    hqH hJ hJ11 (by omega) hJRet hJAll
  let T := (J ∩ H).filter (fun x => spokes G H x = 6)
  let U := W.filter (fun x => spokes G H x = 6)
  have hT2 : T.card = 2 := hCount
  have hqJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) q)
  have hTsub : T ⊆ U := by
    intro x hx
    have hxJH := (mem_filter.mp hx).1
    have hx6 := (mem_filter.mp hx).2
    have hxJ := (mem_inter.mp hxJH).1
    have hxH := (mem_inter.mp hxJH).2
    have hx10 : bareDegree G x = 10 := by
      rcases hTypes x hxJH with ⟨hb, _⟩ | ⟨_, hs⟩
      · exact hb
      · omega
    have hxu : x ≠ u := fun e => by subst x; omega
    have hxB : x ∉ B := by
      intro hxB
      have hux : Bare G u x := (mem_filter.mp hxB).2
      have hb := rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2 hxH hux
      omega
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩, hx6⟩
  have hqU : q ∈ U := mem_filter.mpr ⟨hqW, hq6⟩
  have hqT : q ∉ T := fun h => hqJ (mem_inter.mp (mem_filter.mp h).1).1
  have hInsert : insert q T ⊆ U := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hqU
    · exact hTsub hx
  have hU3 : 3 ≤ U.card := by
    have hc := card_le_card hInsert
    rw [card_insert_of_notMem hqT, hT2] at hc
    omega
  have hEach : ∀ x ∈ U, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hx6 := (mem_filter.mp hx).2
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hSubSum := sum_le_sum_of_subset_of_nonneg (s := U) (t := W)
    (f := fun x => 7 - spokes G H x) (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ W, (7 - spokes G H x)) ≤ 2 at hDelta
  omega

open Classical in
/-- The external triple forced by a (9,7) neighbor consists of one (10,5)
high and two (9,7) highs. -/
theorem rank_twelve_eleven_two_nine_seven_external_triple_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    let W := (H \ bareRow G u).erase u
    ∃ q ∈ W, bareDegree G q = 10 ∧ spokes G H q = 5 ∧
      ∀ x ∈ W, x ≠ q → bareDegree G x = 9 ∧ spokes G H x = 7 := by
  let W := (H \ bareRow G u).erase u
  obtain ⟨hW3, hWind, hGradeSum, hDelta⟩ :=
    rank_twelve_eleven_two_nine_seven_forces_external_triple c hH hAlpha hSpokes
      huH hu11 hu2 hvH huv hv9 hv7
  change W.card = 3 at hW3
  change G.IsIndepSet W at hWind
  change 28 ≤ ∑ x ∈ W, bareDegree G x at hGradeSum
  change (∑ x ∈ W, (7 - spokes G H x)) ≤ 2 at hDelta
  have hEachSpoke (x : Fin 67) (hx : x ∈ W) : 5 ≤ spokes G H x := by
    have hs := hSpokes x (mem_sdiff.mp (mem_of_mem_erase hx)).1
    have ht := single_le_sum (s := W) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    omega
  have hEachCap (x : Fin 67) (hx : x ∈ W) : bareDegree G x ≤ 10 := by
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hx)).1
    have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
    by_contra! hn
    have hb11 : bareDegree G x = 11 := by omega
    have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hb11
    have hs5 := hEachSpoke x hx
    omega
  have hExists : ∃ q ∈ W, bareDegree G q = 10 := by
    by_contra! hn
    have hs := sum_le_sum (s := W) (show ∀ x ∈ W, bareDegree G x ≤ 9 from by
      intro x hx
      have hb := hEachCap x hx
      have hh := hn x hx
      omega)
    rw [sum_const, smul_eq_mul, hW3] at hs
    omega
  obtain ⟨q, hqW, hq10⟩ := hExists
  have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
  have hq6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hqH hq10
  have hq5 := hEachSpoke q hqW
  have hqNot6 : spokes G H q ≠ 6 := fun he =>
    rank_twelve_eleven_two_external_triple_no_ten_six c hH hAlpha hSpokes huH hu11 hu2 hWind hDelta hqW hq10 he
  have hqSpokes : spokes G H q = 5 := by omega
  have hDeltaSplit := sum_erase_add W (fun x => 7 - spokes G H x) hqW
  rw [hqSpokes] at hDeltaSplit
  have hOtherDelta : (∑ x ∈ W.erase q, (7 - spokes G H x)) = 0 := by omega
  have hOtherSpokes (x : Fin 67) (hx : x ∈ W.erase q) : spokes G H x = 7 := by
    have hxW := mem_of_mem_erase hx
    have hs := hSpokes x (mem_sdiff.mp (mem_of_mem_erase hxW)).1
    have ht := single_le_sum (s := W.erase q) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    omega
  have hOtherCap (x : Fin 67) (hx : x ∈ W.erase q) : bareDegree G x ≤ 9 := by
    have hxW := mem_of_mem_erase hx
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
    have hs := hOtherSpokes x hx
    have hb := hEachCap x hxW
    by_contra! hn
    have hb10 : bareDegree G x = 10 := by omega
    have hc6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hb10
    omega
  have hOtherCard : (W.erase q).card = 2 := by rw [card_erase_of_mem hqW, hW3]
  have hOtherSum := sum_erase_add W (fun x => bareDegree G x) hqW
  rw [hq10] at hOtherSum
  have hUpper := sum_le_sum hOtherCap
  rw [sum_const, smul_eq_mul, hOtherCard] at hUpper
  have hEq : (∑ x ∈ W.erase q, bareDegree G x) = ∑ _x ∈ W.erase q, (9 : ℕ) := by
    simp [hOtherCard]
    omega
  have hPoint := (sum_eq_sum_iff_of_le hOtherCap).1 hEq
  refine ⟨q, hqW, hq10, hqSpokes, ?_⟩
  intro x hx hxq
  have hxE := mem_erase.mpr ⟨hxq, hx⟩
  exact ⟨hPoint x hxE, hOtherSpokes x hxE⟩

#print axioms rank_twelve_eleven_two_nine_seven_external_triple_profile
#print axioms rank_twelve_eleven_two_external_triple_no_ten_six
end Erdos151.Order67
