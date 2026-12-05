import Order67ManyHighUpperGrades
import Order67TenHighTwelveSpokes

/-! Initial restrictions at independence eleven with twelve highs. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective low_chain_high_bound retained_center_contact)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ T, Safe G T → T.card ≤ 13
  twelve : H.card = 12
  lowGrade : ∀ v ∉ H, bareDegree G v ≤ 5
  eleven : G.indepNum = 11

theorem Context.raw_cap (c : Context G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + 11 * (I ∩ H).card :=
  independent_bare_sum_high_low_cap c.lowGrade (fun v _ =>
    (bare_degree_le_independence_number G v).trans_eq c.eleven)

open Classical in
theorem centered_excess {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (huI : u ∉ I) :
    effective G I + (bareContacts G I u - 2) ≤ ∑ v ∈ I, bareDegree G v := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  omega

open Classical in
private theorem Context.marked_budget (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u ≤
      5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card := by
  have hBound := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hCharge := single_le_sum (s := H \ I) (f := fun v => bareContacts G (I \ H) v)
    (fun _ _ => Nat.zero_le _) hu
  change effective G I + (∑ v ∈ H \ I, bareContacts G (I \ H) v) ≤
    5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hBound
  omega

open Classical in
theorem Context.combined_marked_budget_of_sum (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} {s : Nat} (hI : G.IsIndepSet I) (hu : u ∈ H \ I)
    (hSum : (∑ v ∈ I ∩ H, (bareDegree G v + spokes G H v)) ≤ s) :
    2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) ≤
      10 * (I \ H).card + s + 2 * (H \ I).card := by
  have hRaw := centered_excess hI (mem_sdiff.mp hu).2
  have hMarked := c.marked_budget hI hu
  rw [sum_add_distrib] at hSum
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  omega

open Classical in
theorem Context.combined_marked_budget (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} {s : Nat} (hI : G.IsIndepSet I) (hu : u ∈ H \ I)
    (hSum : ∀ v ∈ I ∩ H, bareDegree G v + spokes G H v ≤ s) :
    2 * effective G I + bareContacts G (I \ H) u + (bareContacts G I u - 2) ≤
      10 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  apply c.combined_marked_budget_of_sum hI hu
  simpa [Nat.mul_comm] using sum_le_sum (s := I ∩ H) hSum

open Classical in
private theorem Context.grade_eleven_spokes_le_six (c : Context G H)
    {u : Fin 67} (hu11 : bareDegree G u = 11) : spokes G H u ≤ 6 := by
  let I := bareRow G u
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI11 : I.card = 11 := hu11
  have hOld (x : Fin 67) (hx : x ∈ I) : Bare G u x := (mem_filter.mp hx).2
  have huI : u ∉ I := fun hx => G.irrefl (hOld u hx).1
  have hContact : bareContacts G I u = 11 := by
    change (I.filter (Bare G u)).card = 11
    rw [filter_eq_self.mpr hOld, hI11]
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (I ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hRaw := c.raw_cap I
  have hCenter := centered_excess hI huI
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.no_max_eleven_width_four_retaining_seven (c : Context G H)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hu : u ∈ H \ I) (hWidth : (I ∩ H).card ≤ 4)
    (hRetain : 7 ≤ bareContacts G (I \ H) u) : False := by
  let S := I ∩ H
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hContact : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hCenter := centered_excess hI (mem_sdiff.mp hu).2
  have hRaw := c.raw_cap I
  have hPart := card_sdiff_add_card_inter I H
  change _ ≤ 5 * (I \ H).card + 11 * S.card at hRaw
  change (I \ H).card + S.card = I.card at hPart
  have hS4 : S.card = 4 := by change S.card ≤ 4 at hWidth; omega
  have hSumB := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSumB
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hAll11 (v : Fin 67) (hv : v ∈ S) : bareDegree G v = 11 := by
    have hGrade := (bare_degree_le_independence_number G v).trans_eq c.eleven
    by_contra hNot
    have hOther := sum_le_sum (s := S.erase v) (g := fun _ => 11) (fun w _ =>
      (bare_degree_le_independence_number G w).trans_eq c.eleven)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hS4] at hOther
    have hSplit := sum_erase_add S (bareDegree G) hv
    omega
  have hSpokes := sum_le_sum (s := S) (g := fun _ => 6)
    (fun v hv => c.grade_eleven_spokes_le_six (hAll11 v hv))
  rw [sum_const, smul_eq_mul, hS4] at hSpokes
  have hMarked := c.marked_budget hI hu
  change effective G I + bareContacts G (I \ H) u ≤
    5 * (I \ H).card + (∑ v ∈ S, spokes G H v) + 2 * (H \ I).card at hMarked
  have hH := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hH
  change (H \ I).card + S.card = 12 at hH
  omega

open Classical in
theorem Context.spokes_at_most_eight (c : Context G H) {u : Fin 67} (hu : u ∈ H) :
    spokes G H u ≤ 8 := by
  by_contra! hMany
  let B := (lows H).filter (Bare G u)
  obtain ⟨C, hCB, hC9⟩ := exists_subset_card_eq (show 9 ≤ B.card from hMany)
  have hCL : C ⊆ lows H := hCB.trans (filter_subset _ _)
  have hC : G.IsIndepSet C := (bareNeighbors_independent G (lows H) u).mono (coe_subset.mpr hCB)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp (hCB hx)).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hSize := (enlargement_chain_bounds hChain).1
  have hMax := hI.card_le_indepNum
  have hWidth := low_chain_high_bound hCL hChain
  have hRaw := c.raw_cap I
  have hPart := card_sdiff_add_card_inter I H
  have hEffective := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEffective
  have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by rw [c.eleven] at hMax; omega
  rcases hCases with rfl | rfl | rfl
  · have hFloor : 52 ≤ effective G I :=
      effective_floor_at_local_nine c.fourFree c.no14 hI hLocal (by omega)
    omega
  · have hFloor : 63 ≤ effective G I :=
      effective_floor_at_local_ten c.fourFree c.no14 hI hLocal (by omega)
    omega
  · obtain ⟨huI, hKeep⟩ := TenHighThirteen.retained_low_spokes_of_chain
      hCL (Subset.refl C) hOld hI hChain (by omega)
    exact c.no_max_eleven_width_four_retaining_seven hI (by omega)
      (mem_sdiff.mpr ⟨hu, huI⟩) (by omega) (by omega)

open Classical in
private theorem Context.eight_spoke_grade_at_most_nine (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) : bareDegree G u ≤ 9 := by
  by_contra! hBig
  have hMax := (bare_degree_le_independence_number G u).trans_eq c.eleven
  have hu10 : bareDegree G u = 10 := by
    by_contra hNot
    have := c.grade_eleven_spokes_le_six (show bareDegree G u = 11 by omega)
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements
    (bareNeighbors_independent G univ u)
  have hChain' : EnlargementChain (bareRow G u) I m := hChain
  have hSize := (enlargement_chain_bounds hChain).1
  change I.card = bareDegree G u + m at hSize
  have hMaxI := hI.card_le_indepNum
  rw [c.eleven] at hMaxI
  have hWidth := enlargement_chain_high_count (H := H) hChain'
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · have hFloor : 63 ≤ effective G I :=
      effective_floor_at_local_ten c.fourFree c.no14 hI hLocal (by omega)
    have hRaw := c.raw_cap I
    have hPart := card_sdiff_add_card_inter I H
    have hCharge := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hCharge
    omega
  · let C := (lows H).filter (Bare G u)
    have hCL : C ⊆ lows H := filter_subset _ _
    have hCB : C ⊆ bareRow G u := fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
    have hC8 : C.card = 8 := hu8
    obtain ⟨huI, hKeep⟩ := TenHighThirteen.retained_low_spokes_of_chain hCL hCB
      (fun v hv => (mem_filter.mp hv).2) hI hChain' (by omega)
    exact c.no_max_eleven_width_four_retaining_seven hI (by omega)
      (mem_sdiff.mpr ⟨hu, huI⟩) (by omega) (by omega)

private theorem Context.grade_spoke_sum_le_seventeen (c : Context G H)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v + spokes G H v ≤ 17 := by
  have hC := c.spokes_at_most_eight hv
  have hGrade := (bare_degree_le_independence_number G v).trans_eq c.eleven
  by_cases hv11 : bareDegree G v = 11
  · have := c.grade_eleven_spokes_le_six hv11
    omega
  by_cases hv8 : spokes G H v = 8
  · have := c.eight_spoke_grade_at_most_nine hv hv8
    omega
  · omega

open Classical in
theorem Context.seven_spoke_grade_at_most_nine (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 9 := by
  by_contra! hBig
  have hCap := c.grade_spoke_sum_le_seventeen hu
  have hu10 : bareDegree G u = 10 := by omega
  let B := bareRow G u
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB10 : B.card = 10 := hu10
  have hOld (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp hx).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hB
  have hSize := (enlargement_chain_bounds hChain).1
  have hMax := hI.card_le_indepNum
  rw [c.eleven] at hMax
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hPart := card_sdiff_add_card_inter I H
  rcases (show m = 0 ∨ m = 1 by omega) with hm | hm
  · have hFloor : 63 ≤ effective G I :=
      effective_floor_at_local_ten c.fourFree c.no14 hI hLocal (by omega)
    obtain ⟨huI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
    have hBound := centered_excess hI huI
    have hRaw := c.raw_cap I
    omega
  · have hFloor : 74 ≤ effective G I :=
      effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal (by omega)
    obtain ⟨huI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
    let C := (lows H).filter (Bare G u)
    have hC7 : C.card = 7 := hu7
    obtain ⟨_, hLowKeep⟩ := TenHighThirteen.retained_low_spokes_of_chain
      (show C ⊆ lows H from filter_subset _ _)
      (show C ⊆ B from fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      (fun x hx => (mem_filter.mp hx).2) hI hChain (by omega)
    have hBoth := c.combined_marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
      (fun _ hv => c.grade_spoke_sum_le_seventeen (mem_inter.mp hv).2)
    have hOmit := card_sdiff_add_card_inter H I
    rw [inter_comm H I, c.twelve] at hOmit
    omega

open Classical in
theorem Context.grade_eleven_spokes_le_five (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hu11 : bareDegree G u = 11) : spokes G H u ≤ 5 := by
  by_contra! hBig
  let I := bareRow G u
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ u
  have hI11 : I.card = 11 := hu11
  have hOld (v : Fin 67) (hv : v ∈ I) : Bare G u v := (mem_filter.mp hv).2
  have huI : u ∉ I := fun hx => G.irrefl (hOld u hx).1
  have hFull : bareContacts G I u = 11 := by
    change (I.filter (Bare G u)).card = 11
    rw [filter_eq_self.mpr hOld, hI11]
  have hLowFull : bareContacts G (I \ H) u = spokes G H u := by
    change ((I \ H).filter (Bare G u)).card = ((lows H).filter (Bare G u)).card
    have hEq : I \ H = (lows H).filter (Bare G u) := by ext x; simp [I, bareRow, lows, and_comm]
    rw [filter_eq_self.mpr (fun x hx => hOld x (mem_sdiff.mp hx).1), hEq]
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (I ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBoth := c.combined_marked_budget hI (mem_sdiff.mpr ⟨hu, huI⟩)
    (fun _ hv => c.grade_spoke_sum_le_seventeen (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hOmit := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hOmit
  omega

theorem Context.grade_spoke_bound_except_eight_nine (c : Context G H)
    {v : Fin 67} (hv : v ∈ H) :
    bareDegree G v + spokes G H v ≤
      16 + if bareDegree G v = 9 ∧ spokes G H v = 8 then 1 else 0 := by
  have hGrade := (bare_degree_le_independence_number G v).trans_eq c.eleven
  have hC := c.spokes_at_most_eight hv
  split
  · exact c.grade_spoke_sum_le_seventeen hv
  · rename_i hNot
    by_cases hv11 : bareDegree G v = 11
    · have := c.grade_eleven_spokes_le_five hv hv11
      omega
    · by_cases hv10 : bareDegree G v = 10
      · by_cases hv8 : spokes G H v = 8
        · have := c.eight_spoke_grade_at_most_nine hv hv8
          omega
        · by_cases hv7 : spokes G H v = 7
          · have := c.seven_spoke_grade_at_most_nine hv hv7
            omega
          · omega
      · omega

#print axioms Context.spokes_at_most_eight
#print axioms Context.seven_spoke_grade_at_most_nine
#print axioms Context.grade_eleven_spokes_le_five
#print axioms Context.grade_spoke_bound_except_eight_nine

end Erdos151.Order67.TwelveHighEleven
