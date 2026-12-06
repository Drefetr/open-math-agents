import Order67TwelveHighUpperInitial
import Order67ElevenHighThirteenAfterNine

/-! Degree bounds at independence twelve when no high has eight low spokes. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_chain_retained_spoke_count retained_center_contact)
open ManyHigh (bareRow bare_row_cut spokeDeficit)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

noncomputable def sevenSpokeLoss (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : Nat :=
  ∑ v ∈ I ∩ H, (7 - spokes G H v)

open Classical in
private theorem seven_spoke_loss_eq {I : Finset (Fin 67)}
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) :
    spokeDeficit G H I = sevenSpokeLoss G H I + (I ∩ H).card := by
  calc
    _ = ∑ v ∈ I ∩ H, ((7 - spokes G H v) + 1) := sum_congr rfl fun v hv => by
      have h := hSpokes v (mem_inter.mp hv).2
      omega
    _ = _ := by simp [sevenSpokeLoss, sum_add_distrib]

open Classical in
theorem Context.no_eight_marked_budget (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + sevenSpokeLoss G H I ≤ 5 * I.card + 24 := by
  have hBudget := c.many.marked_budget hI hu
  rw [c.twelve, seven_spoke_loss_eq hSpokes] at hBudget
  omega

open Classical in
theorem Context.no_eight_twelve_selected_spokes (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    sevenSpokeLoss G H I = 0 ∧ ∀ u ∈ H \ I,
      bareContacts G (I \ H) u = 0 := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hBudget := c.many.unmarked_budget hI
  rw [c.twelve, seven_spoke_loss_eq hSpokes] at hBudget
  refine ⟨by omega, ?_⟩
  intro u hu
  have := c.no_eight_marked_budget hSpokes hI hu
  omega

open Classical in
private theorem Context.no_eight_selected_spokes_eq_seven
    {I : Finset (Fin 67)} (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hLoss : sevenSpokeLoss G H I = 0) {v : Fin 67} (hv : v ∈ I ∩ H) :
    spokes G H v = 7 := by
  have hOne := single_le_sum (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hv
  change 7 - spokes G H v ≤ sevenSpokeLoss G H I at hOne
  have := hSpokes v (mem_inter.mp hv).2
  omega

open Classical in
theorem Context.no_eight_twelve_cut_saturated (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    {v : Fin 67} (hv : v ∈ H \ I) : 2 ≤ bareContacts G (I ∩ H) v := by
  let S := I ∩ H
  let W := H \ I
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.many.fourFree c.many.no14 hI hLocal hI12
  have hLoss := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hI hI12).1
  have hSupply : (∑ v ∈ S, spokes G H v) = 7 * S.card := by
    calc
      _ = ∑ _v ∈ S, (7 : Nat) := sum_congr rfl fun _ hv =>
        Context.no_eight_selected_spokes_eq_seven hSpokes hLoss hv
      _ = _ := by simp [Nat.mul_comm]
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun x hx => c.many.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCover := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, spokes G H x) +
    (∑ x ∈ W, min (bareContacts G S x) 2) at hCover
  rw [hSupply] at hCover
  have hCost : (∑ x ∈ W, min (bareContacts G S x) 2) +
      (∑ x ∈ W, (2 - bareContacts G S x)) = 2 * W.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ W, (2 : Nat) := sum_congr rfl fun _ _ => by omega
      _ = _ := by simp [Nat.mul_comm]
  have hOne := single_le_sum (s := W) (f := fun x => 2 - bareContacts G S x)
    (fun _ _ => Nat.zero_le _) hv
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hHigh : W.card + S.card = 12 := by
    change (H \ I).card + (I ∩ H).card = 12
    rw [inter_comm I H, card_sdiff_add_card_inter, c.twelve]
  change 2 ≤ bareContacts G S v
  omega

open Classical in
theorem bare_row_low_contacts {u : Fin 67} :
    spokes G H u ≤ bareContacts G (bareRow G u \ H) u := by
  apply card_le_card
  intro v hv
  obtain ⟨hvL, hvBare⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvBare⟩, (mem_sdiff.mp hvL).2⟩,
    hvBare⟩

open Classical in
theorem Context.no_eight_grade_le_eleven (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≤ 11 := by
  by_contra! hLarge
  have hMax := (bare_degree_le_independence_number G u).trans_eq hAlpha
  let B := bareRow G u
  have hB12 : B.card = 12 := by change bareDegree G u = 12; omega
  have hB : G.IsIndepSet B := bare_row_independent u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hLost : B ∩ H ⊆ H.erase u := fun v hv => mem_erase.mpr
    ⟨fun h => huB (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
  have hWidth := card_le_card hLost
  rw [card_erase_of_mem hu, c.twelve] at hWidth
  have hSplit := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hSplit
  have hSpoke := bare_row_low_contacts (G := G) (H := H) (u := u)
  change spokes G H u ≤ bareContacts G (B \ H) u at hSpoke
  have hNone := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hB hB12).2 u (mem_sdiff.mpr ⟨hu, huB⟩)
  omega

open Classical in
theorem Context.local_bare_terminal_at_twelve (c : Context G H)
    (hAlpha : G.indepNum = 12) {u : Fin 67} (hu : u ∈ H) (hb : 10 ≤ bareDegree G u) :
    ∃ (I : Finset (Fin 67)) (m : Nat), G.IsIndepSet I ∧ OrdinaryLocal G I ∧
      u ∈ H \ I ∧ I.card = bareDegree G u + m ∧
      (I ∩ H).card + spokes G H u ≤ bareDegree G u + 2 * m ∧
      spokes G H u - m ≤ bareContacts G (I \ H) u ∧
      bareDegree G u - m ≤ bareContacts G I u := by
  let B := bareRow G u
  have hB : B.card = bareDegree G u := rfl
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements (bare_row_independent u)
  have hChain' : EnlargementChain B I m := hChain
  have hBounds := enlargement_chain_bounds hChain'
  have hWidth := enlargement_chain_high_count (H := H) hChain'
  have hMax := hI.card_le_indepNum
  rw [hAlpha] at hMax
  have hSplit := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = _ at hSplit
  have hSmall : m < bareDegree G u := by omega
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain' hSmall
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨_, hTotal⟩ := retained_center_contact hOld hI hChain' (show m < B.card by omega)
  change bareDegree G u - m ≤ bareContacts G I u at hTotal
  exact ⟨I, m, hI, hLocal, mem_sdiff.mpr ⟨hu, huI⟩, by omega, by omega, hKeep, by omega⟩

open Classical in
theorem centered_raw_bound {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (huI : u ∉ I) :
    effective G I + (bareContacts G I u - 2) ≤ ∑ v ∈ I, bareDegree G v := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCut := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  omega

open Classical in
private theorem Context.no_eight_grade_eleven_spokes_le_five (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) : spokes G H u ≤ 5 := by
  by_contra! hMany
  obtain ⟨I, m, hI, hLocal, huI, hSize, _, hKeep, _⟩ :=
    c.local_bare_terminal_at_twelve hAlpha hu (by omega)
  have hMax := hI.card_le_indepNum
  rw [hAlpha] at hMax
  have hI11 : I.card = 11 := by
    by_contra h
    have hNone := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hI (by omega)).2 u huI
    omega
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hMark := c.no_eight_marked_budget hSpokes hI huI
  omega

open Classical in
theorem Context.no_eight_seven_spoke_grade_le_nine (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ H) (hs : spokes G H u = 7) : bareDegree G u ≤ 9 := by
  by_contra! hLarge
  have hMax := c.no_eight_grade_le_eleven hSpokes hAlpha hu
  have hb : bareDegree G u = 10 := by
    by_contra h
    have := c.no_eight_grade_eleven_spokes_le_five hSpokes hAlpha hu (by omega)
    omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hKeep, hAll⟩ :=
    c.local_bare_terminal_at_twelve hAlpha hu (by omega)
  have hTop := hI.card_le_indepNum
  rw [hAlpha] at hTop
  have hRank : I.card = 10 ∨ I.card = 11 := by
    by_contra h
    have hNone := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hI (by omega)).2 u huI
    omega
  have hRaw := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade
    (fun v hv => c.no_eight_grade_le_eleven hSpokes hAlpha (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  have hCentered := centered_raw_bound hI (mem_sdiff.mp huI).2
  have hMark := c.no_eight_marked_budget hSpokes hI huI
  rcases hRank with h | h
  · have : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal h
    omega
  · have : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
    omega

open Classical in
theorem Context.no_eight_eleven_spokes_le_four (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11) : spokes G H u ≤ 4 := by
  by_contra! hLarge
  have hs := c.no_eight_grade_eleven_spokes_le_five hSpokes hAlpha hu hb
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hKeep, hAll⟩ :=
    c.local_bare_terminal_at_twelve hAlpha hu (by omega)
  have hMax := hI.card_le_indepNum
  rw [hAlpha] at hMax
  have hI11 : I.card = 11 := by
    by_contra h
    have hNone := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hI (by omega)).2 u huI
    omega
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal hI11
  have hMark := c.no_eight_marked_budget hSpokes hI huI
  have hLoss : sevenSpokeLoss G H I = 0 := by omega
  have hRaw := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade (fun v hv =>
    c.no_eight_seven_spoke_grade_le_nine hSpokes hAlpha (mem_inter.mp hv).2
      (Context.no_eight_selected_spokes_eq_seven hSpokes hLoss hv))
  have hPart := card_sdiff_add_card_inter I H
  have hCentered := centered_raw_bound hI (mem_sdiff.mp huI).2
  omega

open Classical in
theorem Context.no_eight_ten_spokes_le_five (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (hAlpha : G.indepNum = 12)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 10) : spokes G H u ≤ 5 := by
  by_contra! hLarge
  have hSix : spokes G H u = 6 := by
    have hs := hSpokes u hu
    by_contra h
    have := c.no_eight_seven_spoke_grade_le_nine hSpokes hAlpha hu (by omega)
    omega
  obtain ⟨I, m, hI, hLocal, huI, hSize, hWidth, hKeep, hAll⟩ :=
    c.local_bare_terminal_at_twelve hAlpha hu (by omega)
  have hMax := hI.card_le_indepNum
  rw [hAlpha] at hMax
  have hRank : I.card = 10 ∨ I.card = 11 := by
    by_contra h
    have hNone := (c.no_eight_twelve_selected_spokes hSpokes hAlpha hI (by omega)).2 u huI
    omega
  have hPart := card_sdiff_add_card_inter I H
  have hCentered := centered_raw_bound hI (mem_sdiff.mp huI).2
  have hMark := c.no_eight_marked_budget hSpokes hI huI
  rcases hRank with h | h
  · have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.many.fourFree c.many.no14 hI hLocal h
    let S := I ∩ H
    let T := S.filter fun v => bareDegree G v = 11
    have hNoEmpty : T.Nonempty := by
      by_contra hEmpty
      have hRaw := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade (fun v hv => by
        have hTop := c.no_eight_grade_le_eleven hSpokes hAlpha (mem_inter.mp hv).2
        have hNot : bareDegree G v ≠ 11 := fun he => hEmpty ⟨v, mem_filter.mpr ⟨hv, he⟩⟩
        show bareDegree G v ≤ 10
        omega)
      omega
    have hEach (v : Fin 67) (hv : v ∈ S) :
        bareDegree G v + (if bareDegree G v = 11 then 1 else 0) ≤ 9 + (7 - spokes G H v) := by
      have hvH := (mem_inter.mp hv).2
      have hs := hSpokes v hvH
      have hTop := c.no_eight_grade_le_eleven hSpokes hAlpha hvH
      split
      · have := c.no_eight_eleven_spokes_le_four hSpokes hAlpha hvH (by assumption)
        omega
      · by_cases hs : spokes G H v = 7
        · have := c.no_eight_seven_spoke_grade_le_nine hSpokes hAlpha hvH hs
          omega
        · omega
    have hHigh := sum_le_sum hEach
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hHigh
    change (∑ v ∈ I ∩ H, bareDegree G v) + T.card ≤ (I ∩ H).card * 9 + sevenSpokeLoss G H I at hHigh
    have hT := card_pos.mpr hNoEmpty
    have hRaw := c.many.raw_partition_bound I
    omega
  · have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.many.fourFree c.many.no14 hI hLocal h
    have hLoss : sevenSpokeLoss G H I = 0 := by omega
    have hRaw := independent_bare_sum_high_low_cap (I := I) c.many.lowGrade (fun v hv =>
      c.no_eight_seven_spoke_grade_le_nine hSpokes hAlpha (mem_inter.mp hv).2
        (Context.no_eight_selected_spokes_eq_seven hSpokes hLoss hv))
    omega

#print axioms Context.no_eight_eleven_spokes_le_four
#print axioms Context.no_eight_seven_spoke_grade_le_nine
#print axioms Context.no_eight_ten_spokes_le_five

end Erdos151.Order67.TwelveHighUpper
