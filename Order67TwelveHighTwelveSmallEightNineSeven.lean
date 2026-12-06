import Order67TwelveHighTwelveSmallEightGrades

/-! A seven-spoke grade-nine hub forces the saturated four-isolate twelve-set profile. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split bare_chain_retained_spoke_count
  retained_center_contact)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem retained_nine_terminal (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 9) :
    ∃ (I : Finset (Fin 67)) (m : Nat), G.IsIndepSet I ∧ OrdinaryLocal G I ∧
      u ∈ H \ I ∧ I.card = bareDegree G u + m ∧
      (I ∩ H).card + spokes G H u ≤ bareDegree G u + 2 * m ∧
      spokes G H u - m ≤ bareContacts G (I \ H) u ∧
      bareDegree G u - m ≤ bareContacts G I u := by
  let B := bareRow G u
  have hB9 : B.card = 9 := hb
  have hB : G.IsIndepSet B := bare_row_independent u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hSize := (enlargement_chain_bounds hChain).1
  have hMax := hI.card_le_indepNum.trans_eq hAlpha
  have hm : m < B.card := by omega
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hCut : (B ∩ H).card + spokes G H u = bareDegree G u :=
    (bare_row_cut (G := G) (H := H) u).1
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hm
  obtain ⟨_, hFull⟩ := retained_center_contact (u := u)
    (fun _ hv => (mem_filter.mp hv).2) hI hChain hm
  change bareDegree G u - m ≤ bareContacts G I u at hFull
  exact ⟨I, m, hI, hLocal, mem_sdiff.mpr ⟨hu, huI⟩, by omega, by omega, hKeep, by omega⟩

open Classical in
private theorem Context.twelve_isolated_grade_twice (c : Context G H)
    (hIso : EightSpokesIsolated G H) (hAlpha : G.indepNum = 12)
    (ha : 1 ≤ (eightSpokeHighs G H).card) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {v : Fin 67} (hv : v ∈ H) :
    2 * bareDegree G v + (if spokes G H v = 8 then 2 else 0) ≤
      18 + (7 - spokes G H v) := by
  have hTop := c.twelve_grade_le_eleven_of_isolate hIso hAlpha ha hv
  have hSpokes := c.many.spokesCap v hv
  by_cases hv8 : spokes G H v = 8
  · rw [if_pos hv8, isolated_eight_bare_grade hIso (mem_filter.mpr ⟨hv, hv8⟩)]
    omega
  · rw [if_neg hv8, add_zero]
    by_cases hb11 : bareDegree G v = 11
    · have := (c.twelve_grade_eleven_shape_of_isolate hIso hAlpha ha hv hb11).2
      omega
    · by_cases hb10 : bareDegree G v = 10
      · have hC := c.twelve_grade_ten_spokes_bound_of_small_eights hIso hAlpha ha hFive hv hb10
        split at hC <;> omega
      · omega

open Classical in
private theorem Context.twelve_isolated_raw_twice (c : Context G H)
    (hIso : EightSpokesIsolated G H) (hAlpha : G.indepNum = 12)
    (ha : 1 ≤ (eightSpokeHighs G H).card) (hFive : (eightSpokeHighs G H).card ≤ 5)
    (I : Finset (Fin 67)) :
    2 * (∑ v ∈ I, bareDegree G v) + 2 * (I ∩ eightSpokeHighs G H).card ≤
      10 * I.card + 8 * (I ∩ H).card + spokeDeficitSeven G H I := by
  have hGrade := sum_le_sum (s := I ∩ H) (fun v hv =>
    c.twelve_isolated_grade_twice hIso hAlpha ha hFive (mem_inter.mp hv).2)
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, selected_eight_spoke_highs, sum_const, smul_eq_mul] at hGrade
  change 2 * (∑ v ∈ I ∩ H, bareDegree G v) + (I ∩ eightSpokeHighs G H).card * 2 ≤
    (I ∩ H).card * 18 + spokeDeficitSeven G H I at hGrade
  have hRaw := c.many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.twelve_small_nine_seven_terminal (c : Context G H)
    (hIso : EightSpokesIsolated G H) (hAlpha : G.indepNum = 12)
    (ha : 1 ≤ (eightSpokeHighs G H).card) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 7) :
    (eightSpokeHighs G H).card = 4 ∧
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 12 ∧ u ∉ I ∧
      (I ∩ H).card = 8 ∧ eightSpokeHighs G H ⊆ I ∧
      H.filter (Bare G u) ⊆ I ∧ bareContacts G (I \ H) u = 4 ∧
      (∀ v ∈ (I ∩ H) \ eightSpokeHighs G H, bareDegree G v = 9 ∧ spokes G H v = 7) ∧
      (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 4 := by
  let A := eightSpokeHighs G H
  have huA : u ∉ A := fun h => by have := (mem_filter.mp h).2; omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hKeep, hTotal⟩ :=
    retained_nine_terminal hAlpha hu hb
  let S := I ∩ H
  let K := I ∩ A
  have hTop := hI.card_le_indepNum.trans_eq hAlpha
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  change S.card + spokes G H u ≤ bareDegree G u + 2 * m at hWidth
  have hMark := c.isolated_nonmark_budget hIso hI huI huA
  change effective G I + bareContacts G (I \ H) u + spokeDeficitSeven G H I + 2 * A.card ≤
    5 * I.card + 24 + 3 * K.card at hMark
  have hRaw := c.twelve_isolated_raw_twice hIso hAlpha ha hFive I
  change 2 * (∑ v ∈ I, bareDegree G v) + 2 * K.card ≤
    10 * I.card + 8 * S.card + spokeDeficitSeven G H I at hRaw
  have hK : K.card ≤ A.card := card_le_card inter_subset_right
  have hCenter := centered_raw_bound hI (mem_sdiff.mp huI).2
  have hI12 : I.card = 12 := by
    by_contra hNot
    have hRank : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
    rcases hRank with h | h | h
    · have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal h
      have hCap := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade
        (fun v hv => c.twelve_grade_le_eleven_of_isolate hIso hAlpha ha (mem_inter.mp hv).2)
      change _ ≤ 5 * (I \ H).card + 11 * S.card at hCap
      omega
    · have : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal h
      omega
    · have : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
      change 1 ≤ A.card at ha
      omega
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  change (eightSpokeHighs G H).card ≤ 5 at hFive
  have hA4 : A.card = 4 := by
    change A.card ≤ 5 at hFive
    omega
  have hK4 : K.card = 4 := by omega
  have hS8 : S.card = 8 := by omega
  have hQ : bareContacts G (I \ H) u = 4 := by omega
  have hZero : spokeDeficitSeven G H I = 0 := by omega
  have hAllSum := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hAllSum
  have hE : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 4 := by omega
  have hFull : bareContacts G I u = 6 := by omega
  have hCut := bareContacts_partition (G := G) (I := I) (H := H) u
  change bareContacts G (I \ H) u + bareContacts G S u = bareContacts G I u at hCut
  have hPick : S.filter (Bare G u) = H.filter (Bare G u) := by
    have hCan : S.filter (Bare G u) ⊆ H.filter (Bare G u) := filter_subset_filter _ inter_subset_right
    have hSContact : (S.filter (Bare G u)).card = 2 := by
      change bareContacts G S u = 2
      omega
    have hHContact : (H.filter (Bare G u)).card = 2 := by
      have h := bare_grade_spoke_split (G := G) (H := H) u
      change bareContacts G H u = 2
      omega
    exact eq_of_subset_of_card_le hCan (by omega)
  have hA : K = A := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hEach (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v + (if spokes G H v = 8 then 1 else 0) ≤ 9 := by
    have hvH := (mem_inter.mp hv).2
    have hOne := single_le_sum (f := fun w => 7 - spokes G H w) (fun _ _ => Nat.zero_le _) hv
    change 7 - spokes G H v ≤ spokeDeficitSeven G H I at hOne
    by_cases hv8 : spokes G H v = 8
    · rw [if_pos hv8, isolated_eight_bare_grade hIso (mem_filter.mpr ⟨hvH, hv8⟩)]
    · rw [if_neg hv8, add_zero]
      have hs7 : spokes G H v = 7 := by have := c.many.spokesCap v hvH; omega
      exact c.twelve_seven_spoke_grade_le_nine_with_four_eights hAlpha
        (show (eightSpokeHighs G H).card ≤ 4 from hA4.le) hvH hs7
  have hExact : (∑ v ∈ S, (bareDegree G v + (if spokes G H v = 8 then 1 else 0))) =
      ∑ _v ∈ S, (9 : Nat) := by
    have hCap := sum_le_sum hEach
    have hSplit := c.many.raw_partition_bound I
    change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hSplit
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hCap ⊢
    have hSelected := selected_eight_spoke_highs (G := G) (H := H) I
    change S.filter (fun v => spokes G H v = 8) = K at hSelected
    rw [hSelected] at hCap ⊢
    omega
  refine ⟨hA4, I, hI, hI12, (mem_sdiff.mp huI).2, hS8, ?_, ?_, hQ, ?_, hE⟩
  · have hKI : K ⊆ I := inter_subset_left
    rw [hA] at hKI
    exact hKI
  · intro v hv
    rw [← hPick] at hv
    exact (mem_inter.mp (mem_filter.mp hv).1).1
  · intro v hv
    obtain ⟨hvS, hvA⟩ := mem_sdiff.mp hv
    have hvH := (mem_inter.mp hvS).2
    have hv8 : spokes G H v ≠ 8 := fun h => hvA (mem_filter.mpr ⟨hvH, h⟩)
    have hBalance := (sum_eq_sum_iff_of_le hEach).mp hExact v hvS
    have hOne := single_le_sum (f := fun w => 7 - spokes G H w) (fun _ _ => Nat.zero_le _) hvS
    change 7 - spokes G H v ≤ spokeDeficitSeven G H I at hOne
    have hCap := c.many.spokesCap v hvH
    rw [if_neg hv8, add_zero] at hBalance
    omega

#print axioms Context.twelve_small_nine_seven_terminal

end Erdos151.Order67.TwelveHighUpper
