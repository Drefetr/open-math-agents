import Order67TwelveHighUpperInitial

/-! Low independence and the first spoke bounds at ordinary independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open TwelveHighUpper (low_contacts_drop_at_most_one omitted_of_positive_low_contacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_bare_sum_cap_of_low_grades (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 5 * (I ∩ H).card := by
  have hCap := independent_bare_sum_high_low_cap (I := I) (r := 10) hLowGrade
    (fun v _ => (bare_degree_le_independence_number G v).trans hAlpha.le)
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem ten_bare_sum_add_grade_deficit_cap (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) + ∑ v ∈ I ∩ H, (10 - bareDegree G v) ≤
      5 * I.card + 5 * (I ∩ H).card := by
  have hSum := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSum
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := I \ H) (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  have hHighSum : (∑ v ∈ I ∩ H, bareDegree G v) +
      (∑ v ∈ I ∩ H, (10 - bareDegree G v)) = 10 * (I ∩ H).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ I ∩ H, (10 : Nat) := sum_congr rfl (fun v _ =>
        Nat.add_sub_of_le ((bare_degree_le_independence_number G v).trans hAlpha.le))
      _ = _ := by simp [Nat.mul_comm]
  have hParts := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem ten_centered_bare_sum_lower (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    {I : Finset (Fin 67)} {u : Fin 67} {r : Nat}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hu : u ∉ I) (hKeep : r ≤ bareContacts G I u) :
    63 + (r - 2) ≤ ∑ v ∈ I, bareDegree G v := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten hG hNo14 hI hLocal hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, hu⟩)
  omega

open Classical in
theorem ten_low_independence_le_eight_of_low_grades (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hLow : I ⊆ lows H) : I.card ≤ 8 := by
  by_contra! hLarge
  obtain ⟨C, hCI, hC9⟩ := exists_subset_card_eq hLarge
  have hC := hI.mono (coe_subset.mpr hCI)
  have hCL := hCI.trans hLow
  have hLocal : OrdinaryLocal G C := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hC hNot
    have hJ10 : J.card = 10 := by rw [hStep.size, hC9]
    have hWidth := step_high_bound (H := H) hStep
    rw [low_inter_empty hCL, card_empty, zero_add] at hWidth
    have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ
      (ordinary_local_of_maximum_independent hJ (hJ10.trans hAlpha.symm)) hJ10
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade J
    omega
  have hFloor : 52 ≤ effective G C := effective_floor_at_local_nine hG hNo14 hC hLocal hC9
  have hRaw := bareDegree_sum_eq_effective_add_excess hC
  change (∑ v ∈ C, bareDegree G v) = effective G C + _ at hRaw
  have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade C
  rw [low_inter_empty hCL, card_empty, hC9] at hCap
  omega

open Classical in
theorem ten_spokes_le_eight_of_low_grades (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) (u : Fin 67) : spokes G H u ≤ 8 :=
  ten_low_independence_le_eight_of_low_grades hG hNo14 hAlpha hLowGrade
    (bareNeighbors_independent G (lows H) u) (filter_subset _ _)

open Classical in
theorem ten_grade_ten_neighbors_bare (hAlpha : G.indepNum = 10)
    {u v : Fin 67} (hu10 : bareDegree G u = 10) (huv : G.Adj u v) : Bare G u v := by
  by_contra hn
  let B := univ.filter (Bare G u)
  have hB10 : B.card = 10 := hu10
  have hvB : v ∉ B := fun hv => hn (mem_filter.mp hv).2
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hI := indep_insert_of_misses hB (fun w hw hvw =>
    (mem_filter.mp hw).2.2 ⟨v, huv.symm, hvw⟩)
  have hUpper := hI.card_le_indepNum
  rw [card_insert_of_notMem hvB, hB10, hAlpha] at hUpper
  omega

open Classical in
theorem ten_grade_ten_spokes_le_five_of_low_grades (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu10 : bareDegree G u = 10) : spokes G H u ≤ 5 := by
  let B := univ.filter (Bare G u)
  have hB10 : B.card = 10 := hu10
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hKeep : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    rw [filter_eq_self.mpr (fun v hv => (mem_filter.mp hv).2), hB10]
  have hWidth : (B ∩ H).card + spokes G H u = 10 := by
    have hPart := card_sdiff_add_card_inter B H
    have hLow : B \ H = (lows H).filter (Bare G u) := by ext v; simp [B, lows, and_comm]
    rw [hLow] at hPart
    change spokes G H u + (B ∩ H).card = B.card at hPart
    omega
  have hLower := ten_centered_bare_sum_lower hG hNo14 hAlpha hB hB10 huB hKeep.ge
  have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade B
  omega

open Classical in
theorem ten_no_width_three_retaining_five_lows (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 3) (hKeep : 5 ≤ bareContacts G (I \ H) u) : False := by
  have huI := omitted_of_positive_low_contacts hI
    (by omega : 0 < bareContacts G (I \ H) u)
  have hContact := bareContacts_partition (I := I) (H := H) (G := G) u
  have hLower := ten_centered_bare_sum_lower hG hNo14 hAlpha hI hI10 huI (by
    omega : 5 ≤ bareContacts G I u)
  have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade I
  omega

open Classical in
theorem ten_no_nine_width_one_retaining_six_lows (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {J : Finset (Fin 67)} {u : Fin 67} (hJ : G.IsIndepSet J) (hJ9 : J.card = 9)
    (hWidth : (J ∩ H).card ≤ 1) (hKeep : 6 ≤ bareContacts G (J \ H) u) : False := by
  have hLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
    have hWidthI := step_high_bound (H := H) hStep
    have hKeepI := low_contacts_drop_at_most_one (H := H) u hStep
    exact ten_no_width_three_retaining_five_lows hG hNo14 hAlpha hLowGrade hI hI10
      (by omega) (by omega : 5 ≤ bareContacts G (I \ H) u)
  have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hJ9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
  have hCap := ten_bare_sum_cap_of_low_grades hAlpha hLowGrade J
  omega

open Classical in
theorem ten_eight_spoke_neighbors_low_and_bare (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u x : Fin 67} (hu8 : spokes G H u = 8) (hx : G.Adj u x) :
    x ∈ (lows H).filter (Bare G u) := by
  let C := (lows H).filter (Bare G u)
  by_contra hxC
  change x ∉ C at hxC
  let J := insert x C
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hJ : G.IsIndepSet J := indep_insert_of_misses (bareNeighbors_independent G (lows H) u)
    (fun v hv hEdge => (mem_filter.mp hv).2.2 ⟨x, hx.symm, hEdge⟩)
  have hJ9 : J.card = 9 := by
    change (insert x C).card = 9
    rw [card_insert_of_notMem hxC, hC8]
  have hWidth : (J ∩ H).card ≤ 1 := by
    have hSub : J ∩ H ⊆ {x} := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvJ with rfl | hvC
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hCL hvC)).2 hvH).elim
    simpa using card_le_card hSub
  have hSub : C ⊆ (J \ H).filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hv, (mem_sdiff.mp (hCL hv)).2⟩,
      (mem_filter.mp hv).2⟩
  have hKeep : C.card ≤ bareContacts G (J \ H) u := card_le_card hSub
  exact ten_no_nine_width_one_retaining_six_lows hG hNo14 hAlpha hLowGrade (u := u) hJ hJ9 hWidth
    (by omega)

open Classical in
theorem ten_eight_spoke_grade_eq_eight (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10)
    (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5) {u : Fin 67}
    (hu8 : spokes G H u = 8) : bareDegree G u = 8 := by
  rw [← hu8]
  apply congrArg card
  ext v
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => mem_filter.mp
    (ten_eight_spoke_neighbors_low_and_bare hG hNo14 hAlpha hLowGrade hu8 h.1), And.right⟩

#print axioms ten_low_independence_le_eight_of_low_grades
#print axioms ten_eight_spoke_neighbors_low_and_bare

end
end Erdos151.Order67.ElevenHighThirteen
