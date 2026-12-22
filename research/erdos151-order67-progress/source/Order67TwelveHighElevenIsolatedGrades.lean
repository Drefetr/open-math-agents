import Order67TwelveHighElevenIsolatedBudget

/-! Remaining degree and spoke restrictions when an eight-spoke high exists. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective rankFloor bare_grade_spoke_split)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem Context.isolated_terminal_floor (c : Context G H) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hLower : 9 ≤ I.card) :
    rankFloor I.card ≤ effective G I := by
  have hUpper := hI.card_le_indepNum
  rw [c.eleven] at hUpper
  have hRank : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hRank with h | h | h
  · simpa [rankFloor, h] using effective_floor_at_local_nine c.fourFree c.no14 hI hLocal h
  · simpa [rankFloor, h] using effective_floor_at_local_ten c.fourFree c.no14 hI hLocal h
  · simpa [rankFloor, h] using effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal h

open Classical in
theorem Context.grade_eleven_after_isolation (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) :
    (isolates G H).card ≤ 1 ∧ spokes G H u + 2 * (isolates G H).card ≤ 5 := by
  let A := isolates G H
  have huA : u ∉ A := fun h => by have := c.isolate_grade h; omega
  have hNbr : H.filter (Bare G u) ⊆ (H \ A).erase u := by
    intro v hv
    obtain ⟨hvH, hBare⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨hBare.1.ne.symm, mem_sdiff.mpr ⟨hvH, fun hvA =>
      c.isolate_no_high_edge hvA hu hBare.1.symm⟩⟩
  have hNbrCount := card_le_card hNbr
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hu, huA⟩), card_sdiff_of_subset isolates_subset, c.twelve] at hNbrCount
  change bareContacts G H u ≤ 12 - A.card - 1 at hNbrCount
  have hCount : A.card < 12 := by
    have hRest := card_pos.mpr ⟨u, mem_sdiff.mpr ⟨hu, huA⟩⟩
    rw [card_sdiff_of_subset isolates_subset, c.twelve] at hRest
    change 0 < 12 - A.card at hRest
    omega
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  obtain ⟨I, m, hI, hLocal, huI, hSize, _, hFresh, hKeep, _⟩ :=
    c.isolated_bare_terminal hu (by omega)
  have hMax := hI.card_le_indepNum
  rw [c.eleven] at hMax
  have hI11 : I.card = 11 := by omega
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hMark := c.isolated_marked_budget hI huI
  change effective G I + bareContacts G (I \ H) u + sevenDeficit G H I + 2 * A.card ≤
    5 * I.card + 24 + 3 * (I ∩ A).card + (if u ∈ A then 2 else 0) at hMark
  rw [if_neg huA] at hMark
  change (I ∩ A).card ≤ 2 * m at hFresh
  change A.card ≤ 1 ∧ spokes G H u + 2 * A.card ≤ 5
  omega

open Classical in
private theorem Context.no_grade_ten_six_of_isolate (c : Context G H)
    (ha : 1 ≤ (isolates G H).card) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 10) (hs : spokes G H u = 6) : False := by
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hFresh, hKeep, hAll⟩ :=
    c.isolated_bare_terminal hu (by omega)
  have huA : u ∉ isolates G H := fun h => by have := c.isolate_grade h; omega
  have hK : (I ∩ isolates G H).card ≤ (isolates G H).card := card_le_card inter_subset_right
  have hMax := hI.card_le_indepNum
  rw [c.eleven] at hMax
  have hFloor := c.isolated_terminal_floor hI hLocal (by omega)
  have hMark := c.isolated_marked_budget hI huI
  rw [if_neg huA] at hMark
  have hRaw := c.isolated_raw_budget hI (mem_sdiff.mp huI).2 (d := 1) (s := 9) (by decide)
    (fun v hv hvA => by
      have hvH := (mem_inter.mp hv).2
      have hSpoke := c.spokes_at_most_eight hvH
      have hv8 : spokes G H v ≠ 8 := fun h => hvA (mem_filter.mpr ⟨hvH, h⟩)
      have hCap := c.grade_spoke_bound_except_eight_nine hvH
      split at hCap
      · rename_i hType
        exact (hv8 hType.2).elim
      · have hOrd := (bare_degree_le_independence_number G v).trans_eq c.eleven
        by_cases hv7 : spokes G H v = 7
        · have := c.seven_spoke_grade_at_most_nine hvH hv7
          omega
        · by_cases hv11 : bareDegree G v = 11
          · have := (c.grade_eleven_after_isolation hvH hv11).2
            omega
          · omega)
  have hRank : I.card = 10 ∨ I.card = 11 := by omega
  rcases hRank with h | h <;> simp [rankFloor, h] at hFloor <;> omega

open Classical in
theorem Context.double_grade_after_isolation (c : Context G H) (ha : 1 ≤ (isolates G H).card)
    {v : Fin 67} (hv : v ∈ H) (hvA : v ∉ isolates G H) :
    2 * bareDegree G v ≤ 18 + (7 - spokes G H v) := by
  have hv8 : spokes G H v ≠ 8 := fun h => hvA (mem_filter.mpr ⟨hv, h⟩)
  have hSpoke := c.spokes_at_most_eight hv
  have hMax := (bare_degree_le_independence_number G v).trans_eq c.eleven
  by_cases h11 : bareDegree G v = 11
  · have := (c.grade_eleven_after_isolation hv h11).2
    omega
  · by_cases h10 : bareDegree G v = 10
    · have hSix : spokes G H v ≠ 6 := fun h => c.no_grade_ten_six_of_isolate ha hv h10 h
      by_cases h7 : spokes G H v = 7
      · have := c.seven_spoke_grade_at_most_nine hv h7
        omega
      · omega
    · omega

open Classical in
theorem Context.no_grade_nine_seven_of_isolate (c : Context G H)
    (ha : 1 ≤ (isolates G H).card) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 9) (hs : spokes G H u = 7) : False := by
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, _, hKeep, hAll⟩ :=
    c.isolated_bare_terminal hu (by omega)
  have huA : u ∉ isolates G H := fun h => by have := c.isolate_grade h; omega
  have hK : (I ∩ isolates G H).card ≤ (isolates G H).card := card_le_card inter_subset_right
  have hMax := hI.card_le_indepNum
  rw [c.eleven] at hMax
  have hFloor := c.isolated_terminal_floor hI hLocal (by omega)
  have hMark := c.isolated_marked_budget hI huI
  rw [if_neg huA] at hMark
  have hRaw := c.isolated_raw_budget hI (mem_sdiff.mp huI).2 (d := 2) (s := 18) (by decide)
    (fun v hv h => c.double_grade_after_isolation ha (mem_inter.mp hv).2 h)
  have hSimple := c.raw_cap I
  have hCentered := centered_excess hI (mem_sdiff.mp huI).2
  have hPart := card_sdiff_add_card_inter I H
  have hRank : I.card = 9 ∨ I.card = 10 ∨ I.card = 11 := by omega
  rcases hRank with h | h | h <;> simp [rankFloor, h] at hFloor <;> omega

open Classical in
theorem Context.grade_after_isolation (c : Context G H) (ha : 1 ≤ (isolates G H).card)
    {v : Fin 67} (hv : v ∈ H) (hvA : v ∉ isolates G H) :
    bareDegree G v ≤ 8 + (7 - spokes G H v) := by
  have hDouble := c.double_grade_after_isolation ha hv hvA
  have hNot : spokes G H v ≠ 8 := fun h => hvA (mem_filter.mpr ⟨hv, h⟩)
  have hSpoke := c.spokes_at_most_eight hv
  by_cases h7 : spokes G H v = 7
  · by_contra! hLarge
    exact c.no_grade_nine_seven_of_isolate ha hv (by omega) h7
  · omega

open Classical in
theorem Context.grade_ten_after_isolation (c : Context G H)
    (ha : 1 ≤ (isolates G H).card) {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 10) :
    spokes G H u ≤ 4 ∧ (isolates G H).card ≤ 4 := by
  have huA : u ∉ isolates G H := fun h => by have := c.isolate_grade h; omega
  have hGrade := c.double_grade_after_isolation ha hu huA
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hFresh, hKeep, hAll⟩ :=
    c.isolated_bare_terminal hu (by omega)
  have hK : (I ∩ isolates G H).card ≤ (isolates G H).card := card_le_card inter_subset_right
  have hMax := hI.card_le_indepNum
  rw [c.eleven] at hMax
  have hFloor := c.isolated_terminal_floor hI hLocal (by omega)
  have hMark := c.isolated_marked_budget hI huI
  rw [if_neg huA] at hMark
  have hRaw := c.isolated_raw_budget hI (mem_sdiff.mp huI).2 (d := 1) (s := 8) (by decide)
    (fun v hv h => by simpa only [one_mul] using c.grade_after_isolation ha (mem_inter.mp hv).2 h)
  have hRank : I.card = 10 ∨ I.card = 11 := by omega
  have hSpoke : spokes G H u ≤ 4 := by
    rcases hRank with h | h <;> simp [rankFloor, h] at hFloor <;> omega
  have hNbr : H.filter (Bare G u) ⊆ (H \ isolates G H).erase u := by
    intro v hv
    obtain ⟨hvH, hBare⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨hBare.1.ne.symm, mem_sdiff.mpr ⟨hvH, fun hvA =>
      c.isolate_no_high_edge hvA hu hBare.1.symm⟩⟩
  have hCount := card_le_card hNbr
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨hu, huA⟩), card_sdiff_of_subset isolates_subset, c.twelve] at hCount
  change bareContacts G H u ≤ 12 - (isolates G H).card - 1 at hCount
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  have hMany : (isolates G H).card ≤ 4 := by
    rcases hRank with h | h <;> simp [rankFloor, h] at hFloor <;> omega
  exact ⟨hSpoke, hMany⟩

#print axioms Context.grade_ten_after_isolation

end Erdos151.Order67.TwelveHighEleven
