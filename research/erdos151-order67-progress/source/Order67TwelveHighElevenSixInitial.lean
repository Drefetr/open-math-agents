import Order67TwelveHighElevenInitial
import Order67ElevenHighTenSixBranch

/-! The five-high maximum support when all high spokes are at most six. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective low_bare_contacts_after_enlargement)
open ManyHigh (bareRow bare_row_cut)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

noncomputable def sixDeficit (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : Nat :=
  ∑ v ∈ I ∩ H, (6 - spokes G H v)

open Classical in
private theorem six_deficit_sum {I : Finset (Fin 67)}
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) :
    sixDeficit G H I + (∑ v ∈ I ∩ H, spokes G H v) = 6 * (I ∩ H).card := by
  unfold sixDeficit
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ I ∩ H, (6 : Nat) := sum_congr rfl fun v hv =>
      Nat.sub_add_cancel (hSpokes v (mem_inter.mp hv).2)
    _ = _ := by simp [Nat.mul_comm]

open Classical in
theorem Context.six_unmarked_budget (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) :
    effective G I + (I ∩ H).card + sixDeficit G H I +
      (∑ v ∈ H \ I, (2 - bareContacts G (I ∩ H) v)) ≤ 5 * I.card + 24 := by
  have hBase := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ v ∈ I \ H, bareDegree G v) +
    (∑ v ∈ I ∩ H, spokes G H v) + _ at hBase
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSupply := six_deficit_sum (I := I) hSpokes
  have hCount := card_sdiff_add_card_inter I H
  have hH := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hH
  have hCut : (∑ v ∈ H \ I, min (bareContacts G (I ∩ H) v) 2) +
      (∑ v ∈ H \ I, (2 - bareContacts G (I ∩ H) v)) = 2 * (H \ I).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ H \ I, (2 : Nat) := sum_congr rfl fun _ _ => by omega
      _ = _ := by simp [Nat.mul_comm]
  omega

open Classical in
theorem Context.six_marked_budget (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + (I ∩ H).card + sixDeficit G H I ≤ 5 * I.card + 24 := by
  have hBudget := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  change effective G I + (∑ v ∈ H \ I, bareContacts G (I \ H) v) ≤
    5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card at hBudget
  have hContact := single_le_sum (f := fun v => bareContacts G (I \ H) v) (fun _ _ => Nat.zero_le _) hu
  have hSupply := six_deficit_sum (I := I) hSpokes
  have hIpart := card_sdiff_add_card_inter I H
  have hHpart := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hHpart
  omega

open Classical in
theorem Context.six_no_eleven_retaining_two (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hu : u ∈ H \ I)
    (hKeep : 2 ≤ bareContacts G (I \ H) u) : False := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hRaw := centered_excess hI (mem_sdiff.mp hu).2
  have hCap := c.raw_cap I
  have hPart := card_sdiff_add_card_inter I H
  have hMark := c.six_marked_budget hSpokes hI hu
  omega

open Classical in
theorem Context.six_grade_le_ten (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {u : Fin 67} (hu : u ∈ H) :
    bareDegree G u ≤ 10 := by
  by_contra! hLarge
  have hMax := (bare_degree_le_independence_number G u).trans_eq c.eleven
  let B := bareRow G u
  have hB11 : B.card = 11 := by change bareDegree G u = 11; omega
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hLocal := ordinary_local_of_maximum_independent hB (hB11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hUnmarked := c.six_unmarked_budget hSpokes hB
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hSpoke : spokes G H u ≤ bareContacts G (B \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxL, hxBare⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxBare⟩, (mem_sdiff.mp hxL).2⟩,
      hxBare⟩
  exact c.six_no_eleven_retaining_two hSpokes hB hB11 (mem_sdiff.mpr ⟨hu, huB⟩) (by omega)

open Classical in
theorem Context.six_grade_ten_spokes_le_five (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {u : Fin 67} (hu : u ∈ H)
    (hb : bareDegree G u = 10) : spokes G H u ≤ 5 := by
  by_contra! hMany
  let B := bareRow G u
  have hB10 : B.card = 10 := hb
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have huB : u ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hKeep : spokes G H u ≤ bareContacts G (B \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxL, hxBare⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxBare⟩, (mem_sdiff.mp hxL).2⟩,
      hxBare⟩
  have hLocal : OrdinaryLocal G B := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hB hNot
    have hSize := hStep.size
    have hRetain := low_bare_contacts_after_enlargement (H := H) u hStep
    have huI := ElevenHighThirteen.center_omitted_of_positive_low_bare_contacts hI
      (by omega : 0 < bareContacts G (I \ H) u)
    exact c.six_no_eleven_retaining_two hSpokes hI (by omega) (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hPart := card_sdiff_add_card_inter B H
  have hFull : bareContacts G B u = 10 := by
    change (B.filter (Bare G u)).card = 10
    have hOld (x : Fin 67) (hx : x ∈ B) : Bare G u x := (mem_filter.mp hx).2
    rw [filter_eq_self.mpr hOld, hB10]
  have hCentered := centered_excess hB huB
  have hRaw := independent_bare_sum_high_low_cap (H := H) (I := B) c.lowGrade
    (fun v hv => c.six_grade_le_ten hSpokes (mem_inter.mp hv).2)
  omega

open Classical in
theorem Context.six_raw_grade_deficit (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 4 * (I ∩ H).card + sixDeficit G H I := by
  have hHigh (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 + (6 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hMax := c.six_grade_le_ten hSpokes hvH
    by_cases hTen : bareDegree G v = 10
    · have := c.six_grade_ten_spokes_le_five hSpokes hvH hTen
      omega
    · omega
  have hB := sum_le_sum (s := I ∩ H) hHigh
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hB
  change _ ≤ (I ∩ H).card * 9 + sixDeficit G H I at hB
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.six_maximum_support (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) :
    (I ∩ H).card = 5 ∧ (∀ v ∈ I ∩ H, spokes G H v = 6) ∧
      (∀ v ∈ H \ I, 2 ≤ bareContacts G (I ∩ H) v) ∧
      (∑ v ∈ I ∩ H, bareDegree G v) ≥ 44 := by
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.six_unmarked_budget hSpokes hI
  have hRaw := c.six_raw_grade_deficit hSpokes I
  have hEff := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hEff
  have hWidth : (I ∩ H).card = 5 := by omega
  refine ⟨hWidth, ?_, ?_, ?_⟩
  · intro v hv
    have hDef := single_le_sum (f := fun v => 6 - spokes G H v) (fun _ _ => Nat.zero_le _) hv
    change 6 - spokes G H v ≤ sixDeficit G H I at hDef
    have := hSpokes v (mem_inter.mp hv).2
    omega
  · intro v hv
    have hLoss := single_le_sum (f := fun w => 2 - bareContacts G (I ∩ H) w) (fun _ _ => Nat.zero_le _) hv
    omega
  · have hPart := card_sdiff_add_card_inter I H
    have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
      (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    omega

open Classical in
theorem Context.six_grade_nine_neighborhood_pure (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {u x : Fin 67}
    (hu : u ∈ H) (hb : bareDegree G u = 9) (hs : spokes G H u = 6)
    (hx : G.Adj u x) : Bare G u x := by
  by_contra hNonbare
  let B := bareRow G u
  let J := insert x B
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hxB : x ∉ B := fun h => hNonbare (mem_filter.mp h).2
  have hJ : G.IsIndepSet J := indep_insert_of_misses hB fun v hv h =>
    (mem_filter.mp hv).2.2 ⟨x, hx.symm, h⟩
  have hJ10 : J.card = 10 := by
    change (insert x B).card = 10
    rw [card_insert_of_notMem hxB, show B.card = 9 from hb]
  have huJ : u ∉ J := fun h => (mem_insert.mp h).elim
    (fun h => G.irrefl (h ▸ hx)) (fun h => G.irrefl (mem_filter.mp h).2.1)
  have hWidth : (J ∩ H).card ≤ 4 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = _ at hCut
    have hCover : J ∩ H ⊆ insert x (B ∩ H) := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvJ with h | h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_inter.mpr ⟨h, hvH⟩)
    exact (card_le_card hCover).trans ((card_insert_le _ _).trans (by omega))
  have hKeep : 6 ≤ bareContacts G (J \ H) u := by
    rw [← hs]
    apply card_le_card
    intro v hv
    obtain ⟨hvL, hvBare⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hvBare⟩), (mem_sdiff.mp hvL).2⟩, hvBare⟩
  have hTotal : 9 ≤ bareContacts G J u := by
    rw [← hb]
    exact card_le_card (show B ⊆ J.filter (Bare G u) from fun v hv =>
      mem_filter.mpr ⟨mem_insert_of_mem hv, (mem_filter.mp hv).2⟩)
  have hLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hSize := hStep.size
    have hR := low_bare_contacts_after_enlargement (H := H) u hStep
    have huI := ElevenHighThirteen.center_omitted_of_positive_low_bare_contacts hI
      (by omega : 0 < bareContacts G (I \ H) u)
    exact c.six_no_eleven_retaining_two hSpokes hI (by omega) (mem_sdiff.mpr ⟨hu, huI⟩) (by omega)
  have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal hJ10
  have hMark := c.six_marked_budget hSpokes hJ (mem_sdiff.mpr ⟨hu, huJ⟩)
  have hRaw := c.six_raw_grade_deficit hSpokes J
  have hCenter := centered_excess hJ huJ
  omega

#print axioms Context.six_maximum_support
#print axioms Context.six_grade_nine_neighborhood_pure

end Erdos151.Order67.TwelveHighEleven
