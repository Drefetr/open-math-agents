import Order67TwelveHighElevenIsolatedGrades

/-! Retained ranks around an isolated eight-spoke hub at independence eleven. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective step_high_bound low_bare_contacts_after_enlargement
  center_omitted_of_positive_low_bare_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.selected_grade_excess (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    (ha : 1 ≤ (isolates G H).card) (hI : G.IsIndepSet I) (huI : u ∉ I) :
    let S := I ∩ H
    let A := isolates G H
    let D := S \ A
    let E := ∑ v ∈ D, (bareDegree G v - 8)
    let M := (D.filter fun v => 10 ≤ bareDegree G v).card
    effective G I + (bareContacts G I u - 2) ≤ 5 * I.card + 3 * S.card + E ∧
      E + M ≤ sevenDeficit G H I ∧
      E ≤ 3 * (S.card - (I ∩ A).card) ∧
      E ≤ S.card - (I ∩ A).card + 2 * M ∧
      (2 ≤ A.card → E ≤ S.card - (I ∩ A).card + M ∧ E ≤ 2 * (S.card - (I ∩ A).card)) ∧
      (5 ≤ A.card → E ≤ S.card - (I ∩ A).card) := by
  let S := I ∩ H
  let A := isolates G H
  let K := I ∩ A
  let D := S \ A
  let E := ∑ v ∈ D, (bareDegree G v - 8)
  let M := (D.filter fun v => 10 ≤ bareDegree G v).card
  have hKS : K ⊆ S := inter_subset_inter Subset.rfl isolates_subset
  have hD : S \ K = D := by
    ext v
    simp only [S, K, D, mem_inter, mem_sdiff]
    tauto
  have hPart := card_sdiff_add_card_eq_card hKS
  rw [hD] at hPart
  have hTotal := card_sdiff_add_card_inter I H
  have hHighD : (∑ v ∈ D, bareDegree G v) ≤ 8 * D.card + E := by
    calc
      _ ≤ ∑ v ∈ D, (8 + (bareDegree G v - 8)) := sum_le_sum fun _ _ => by omega
      _ = _ := by simp [E, sum_add_distrib, Nat.mul_comm]
  have hHighK : (∑ v ∈ K, bareDegree G v) = 8 * K.card := by
    calc
      _ = ∑ _v ∈ K, (8 : Nat) := sum_congr rfl fun v hv => c.isolate_grade (mem_inter.mp hv).2
      _ = _ := by simp [Nat.mul_comm]
  have hSplit := sum_sdiff (f := bareDegree G) hKS
  rw [hD, hHighK] at hSplit
  have hWhole := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hWhole
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hRaw := centered_excess hI huI
  have hDGrade (v : Fin 67) (hv : v ∈ D) := (mem_inter.mp (mem_sdiff.mp hv).1).2
  have hPay (v : Fin 67) (hv : v ∈ D) :
      bareDegree G v - 8 + (if 10 ≤ bareDegree G v then 1 else 0) ≤ 7 - spokes G H v := by
    have hvH := hDGrade v hv
    have hGrade := c.grade_after_isolation ha hvH (mem_sdiff.mp hv).2
    have hMax := (bare_degree_le_independence_number G v).trans_eq c.eleven
    split
    · by_cases h11 : bareDegree G v = 11
      · have := (c.grade_eleven_after_isolation hvH h11).2
        omega
      · have := (c.grade_ten_after_isolation ha hvH (by omega)).1
        omega
    · omega
  have hPayments := sum_le_sum (s := D) hPay
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hPayments
  have hDef := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v)
    (show D ⊆ S from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  have hEach3 (v : Fin 67) (_ : v ∈ D) : bareDegree G v - 8 ≤ 3 := by
    have hMax := (bare_degree_le_independence_number G v).trans_eq c.eleven
    omega
  have hE3 : E ≤ 3 * D.card := by
    simpa [E, Nat.mul_comm] using sum_le_sum hEach3
  have hBound {r : Nat} (hDegree : ∀ v ∈ D, bareDegree G v ≤ 9 + r)
      (hSmall : ∀ v ∈ D, bareDegree G v < 10 → bareDegree G v - 8 ≤ 1) :
      E ≤ D.card + M * r := by
    have hEach (v : Fin 67) (hv : v ∈ D) :
        bareDegree G v - 8 ≤ 1 + (if 10 ≤ bareDegree G v then r else 0) := by
      split
      · have := hDegree v hv
        omega
      · have := hSmall v hv (by omega)
        omega
    have hSum := sum_le_sum hEach
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one] at hSum
    exact hSum
  have hSmall (v : Fin 67) (_ : v ∈ D) (h : bareDegree G v < 10) : bareDegree G v - 8 ≤ 1 := by omega
  have hEGeneral := hBound (r := 2) (fun v _ => by
    have := (bare_degree_le_independence_number G v).trans_eq c.eleven
    omega) hSmall
  have hE10 (hA : 2 ≤ A.card) : E ≤ D.card + M ∧ E ≤ 2 * D.card := by
    have hDegree (v : Fin 67) (hv : v ∈ D) : bareDegree G v ≤ 10 := by
      have hMax := (bare_degree_le_independence_number G v).trans_eq c.eleven
      by_contra! hMore
      have := (c.grade_eleven_after_isolation (hDGrade v hv) (by omega)).1
      change 2 ≤ (isolates G H).card at hA
      omega
    refine ⟨by simpa using hBound (r := 1) hDegree hSmall, ?_⟩
    have hEach (v : Fin 67) (hv : v ∈ D) : bareDegree G v - 8 ≤ 2 := by
      have := hDegree v hv
      omega
    simpa [E, Nat.mul_comm] using sum_le_sum hEach
  have hE9 (hA : 5 ≤ A.card) : E ≤ D.card := by
    have hDegree (v : Fin 67) (hv : v ∈ D) : bareDegree G v - 8 ≤ 1 := by
      have hMax := (bare_degree_le_independence_number G v).trans_eq c.eleven
      change 5 ≤ (isolates G H).card at hA
      by_contra! hMore
      by_cases hb : bareDegree G v = 11
      · have := (c.grade_eleven_after_isolation (hDGrade v hv) hb).1
        omega
      · have := (c.grade_ten_after_isolation ha (hDGrade v hv) (by omega)).2
        omega
    simpa [E] using sum_le_sum (s := D) hDegree
  change _ ≤ 5 * I.card + 3 * S.card + E ∧ E + M ≤ sevenDeficit G H I ∧
    E ≤ 3 * (S.card - K.card) ∧ E ≤ S.card - K.card + 2 * M ∧
    (2 ≤ A.card → E ≤ S.card - K.card + M ∧ E ≤ 2 * (S.card - K.card)) ∧
    (5 ≤ A.card → E ≤ S.card - K.card)
  change E + M ≤ _ at hPayments
  change _ ≤ sevenDeficit G H I at hDef
  change (I \ H).card + S.card = I.card at hTotal
  refine ⟨by omega, hPayments.trans hDef, by omega, by omega, ?_, ?_⟩
  · intro hA
    have := hE10 hA
    omega
  · intro hA
    have := hE9 hA
    omega

open Classical in
private theorem isolate_omitted_count {I : Finset (Fin 67)} {u : Fin 67}
    (huA : u ∈ isolates G H) (huI : u ∉ I) :
    (I ∩ isolates G H).card < (isolates G H).card := by
  have hSub : I ∩ isolates G H ⊆ (isolates G H).erase u := fun v hv =>
    mem_erase.mpr ⟨fun h => huI (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  have hCount := card_le_card hSub
  rw [card_erase_of_mem huA] at hCount
  have hPos := card_pos.mpr ⟨u, huA⟩
  omega

open Classical in
private theorem Context.no_isolated_eleven_width_six (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (huA : u ∈ isolates G H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 6) (hKeep : 5 ≤ bareContacts G (I \ H) u) : False := by
  have huI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hOmit := isolate_omitted_count huA huI
  have hMark := c.isolated_marked_budget hI (mem_sdiff.mpr ⟨isolates_subset huA, huI⟩)
  rw [if_pos huA] at hMark
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  obtain ⟨hRaw, hCost, hE3, _, _, hE9⟩ :=
    c.selected_grade_excess (card_pos.mpr ⟨u, huA⟩) hI huI
  by_cases hK : (I ∩ isolates G H).card ≤ 3
  · omega
  · have hMany : 5 ≤ (isolates G H).card := by omega
    have := hE9 hMany
    omega

open Classical in
private theorem Context.no_isolated_ten_width_four (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (huA : u ∈ isolates G H)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 4) (hKeep : 6 ≤ bareContacts G (I \ H) u) : False := by
  have huI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hSize := hStep.size
    have hW := step_high_bound (H := H) hStep
    have hQ := low_bare_contacts_after_enlargement (H := H) u hStep
    exact c.no_isolated_eleven_width_six huA hJ (by omega) (by omega) (by omega)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hOmit := isolate_omitted_count huA huI
  have hMark := c.isolated_marked_budget hI (mem_sdiff.mpr ⟨isolates_subset huA, huI⟩)
  rw [if_pos huA] at hMark
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  obtain ⟨hRaw, hCost, hE3, hGeneral, hE10, _⟩ :=
    c.selected_grade_excess (card_pos.mpr ⟨u, huA⟩) hI huI
  by_cases hW : (I ∩ H).card ≤ 3
  · omega
  · by_cases hK : (I ∩ isolates G H).card = 0
    · omega
    · have hA2 : 2 ≤ (isolates G H).card := by omega
      obtain ⟨hE, hE'⟩ := hE10 hA2
      omega

open Classical in
theorem Context.isolated_nine_width_two_rigidity (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (huA : u ∈ isolates G H)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 2) (hKeep : 7 ≤ bareContacts G (I \ H) u) :
    (I ∩ H).card = 2 ∧ ∀ v ∈ I ∩ H, bareDegree G v = 11 := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hSize := hStep.size
    have hW := step_high_bound (H := H) hStep
    have hQ := low_bare_contacts_after_enlargement (H := H) u hStep
    exact c.no_isolated_ten_width_four huA hJ (by omega) (by omega) (by omega)
  have huI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hRaw := centered_excess hI huI
  have hBound := c.raw_cap I
  have hPart := card_sdiff_add_card_inter I H
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hExact : (I ∩ H).card = 2 := by omega
  refine ⟨hExact, ?_⟩
  intro v hv
  have hMax := (bare_degree_le_independence_number G v).trans_eq c.eleven
  let S := I ∩ H
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun w hw => c.lowGrade w (mem_sdiff.mp hw).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSplit
  have hRest := sum_le_sum (s := S.erase v) (g := fun _ => 11)
    (fun w _ => (bare_degree_le_independence_number G w).trans_eq c.eleven)
  rw [sum_const, smul_eq_mul, card_erase_of_mem (show v ∈ S from hv), show S.card = 2 from hExact] at hRest
  have hBreak := sum_erase_add S (bareDegree G) hv
  omega

#print axioms Context.isolated_nine_width_two_rigidity

end Erdos151.Order67.TwelveHighEleven
