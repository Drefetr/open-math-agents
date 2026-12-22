import Order67TwelveHighElevenSevenGradeEleven

/-! Two adjacent grade-ten five-spoke hubs exclude every seven-spoke high. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound center_omitted_of_positive_low_bare_contacts retained_center_contact)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_symm_seven_ten {v w : Fin 67} (h : Bare G v w) : Bare G w v :=
  ⟨h.1.symm, fun ⟨x, hxw, hxv⟩ => h.2 ⟨x, hxv, hxw⟩⟩

open Classical in
theorem Context.seven_marked_budget_with_shortage (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) {I : Finset (Fin 67)} {p : Fin 67}
    (hI : G.IsIndepSet I) (hp : p ∈ H \ I) :
    effective G I + bareContacts G (I \ H) p + sevenSpokeLoss G H I + markedShortage G H I p ≤
      5 * I.card + 24 := by
  have hMany := (c.seven_upper hSpokes).many.marked_budget hI hp
  have hDef : spokeDeficit G H I = sevenSpokeLoss G H I + (I ∩ H).card := by
    calc
      _ = ∑ v ∈ I ∩ H, ((7 - spokes G H v) + 1) := sum_congr rfl (fun v hv => by
        have := hSpokes v (mem_inter.mp hv).2
        omega)
      _ = _ := by simp [sevenSpokeLoss, sum_add_distrib]
  rw [c.twelve, hDef] at hMany
  omega

open Classical in
private theorem Context.seven_ten_five_row (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hTop : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 8 + (7 - spokes G H w))
    {p : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) (hp5 : spokes G H p = 5) :
    (∀ w ∈ bareRow G p ∩ H, bareDegree G w + spokes G H w = 15) ∧
    (∀ w ∈ (H \ bareRow G p).erase p, bareContacts G (bareRow G p ∩ H) w = 2) ∧
    ∃ w ∈ bareRow G p ∩ H, bareDegree G w = 10 ∧ spokes G H w = 5 := by
  let I := bareRow G p
  let S := I ∩ H
  let W := (H \ I).erase p
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ p
  have hI10 : I.card = 10 := hp10
  have hpI : p ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  rw [hp10] at hCut
  change S.card + spokes G H p = 10 at hCut
  have hS5 : S.card = 5 := by omega
  have hOld (w : Fin 67) (hw : w ∈ I) : Bare G p w := (mem_filter.mp hw).2
  have hBare : bareContacts G I p = 10 := by
    change (I.filter (Bare G p)).card = 10
    rw [filter_eq_self.mpr (fun w (hw : w ∈ I) => hOld w hw), hI10]
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (I \ H) p at hKeep
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by have := hStep.size; omega
    have hJLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans c.eleven.symm)
    have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
    have hWidth := step_high_bound (H := H) hStep
    change (J ∩ H).card ≤ S.card + 2 at hWidth
    have hKeepJ := low_bare_contacts_after_enlargement (H := H) p hStep
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    obtain ⟨hpJ, hTotal⟩ := retained_center_contact hOld hJ hChain (by omega)
    change I.card - 1 ≤ bareContacts G J p at hTotal
    have hMark := (c.seven_upper hSpokes).no_eight_marked_budget hSpokes hJ (mem_sdiff.mpr ⟨hp, hpJ⟩)
    have hCenter := centered_excess hJ hpJ
    have hRaw := c.seven_raw_sum_add_loss hSpokes J (fun _ => 0)
      (fun w hw => by simpa using hGrade w (mem_inter.mp hw).2)
    simp only [sum_const_zero, add_zero] at hRaw
    omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hMark := c.seven_marked_budget_with_shortage hSpokes hI (mem_sdiff.mpr ⟨hp, hpI⟩)
  have hCenter := centered_excess hI hpI
  have hRaw := c.seven_raw_sum_add_loss hSpokes I (fun _ => 0)
    (fun w hw => by simpa using hGrade w (mem_inter.mp hw).2)
  simp only [sum_const_zero, add_zero] at hRaw
  change _ ≤ 5 * I.card + 3 * S.card + sevenSpokeLoss G H I at hRaw
  have hShort : markedShortage G H I p = 0 := by omega
  have hFull (w : Fin 67) (hw : w ∈ S) : bareDegree G w + spokes G H w = 15 := by
    have hs := hSpokes w (mem_inter.mp hw).2
    have hW := hGrade w (mem_inter.mp hw).2
    by_contra hNot
    have hPoint (x : Fin 67) (hx : x ∈ S) :
        bareDegree G x + (if x = w then 1 else 0) ≤ 8 + (7 - spokes G H x) := by
      by_cases he : x = w
      · subst x
        simp
        omega
      · simpa [he] using hGrade x (mem_inter.mp hx).2
    have hStrict := c.seven_raw_sum_add_loss hSpokes I (fun x => if x = w then 1 else 0) hPoint
    change (∑ x ∈ I, bareDegree G x) + (∑ x ∈ S, if x = w then (1 : Nat) else 0) ≤
      5 * I.card + 3 * S.card + sevenSpokeLoss G H I at hStrict
    simp only [sum_ite_eq', hw, if_true] at hStrict
    omega
  have hOutside (w : Fin 67) (hw : w ∈ W) : bareContacts G S w = 2 := by
    have hCharge := single_le_sum (s := W) (f := fun x => 2 - bareContacts G S x)
      (fun _ _ => Nat.zero_le _) hw
    change 2 - bareContacts G S w ≤ markedShortage G H I p at hCharge
    have hE := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I +
      ∑ w ∈ univ \ I, (bareContacts G I w - 2) at hE
    have hPair := add_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ p, hpI⟩)
      (mem_sdiff.mpr ⟨mem_univ w, (mem_sdiff.mp (mem_of_mem_erase hw)).2⟩) (ne_of_mem_erase hw).symm
    have hBound : bareContacts G S w ≤ bareContacts G I w :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    omega
  refine ⟨hFull, hOutside, ?_⟩
  by_contra hNone
  have hCap (w : Fin 67) (hw : w ∈ S) : bareDegree G w ≤ 9 := by
    have hFullW := hFull w hw
    have hTopW := hTop w (mem_inter.mp hw).2
    by_contra! hBig
    exact hNone ⟨w, hw, by omega, by omega⟩
  have hSimple := independent_bare_sum_high_low_cap (I := I) c.lowGrade hCap
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  change _ ≤ 5 * (I \ H).card + 9 * S.card at hSimple
  omega

open Classical in
theorem Context.seven_bare_grade_ten_spokes_le_four (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hTop : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    {v p : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7)
    (hp : p ∈ H) (hp10 : bareDegree G p = 10) : spokes G H p ≤ 4 := by
  by_contra! hBig
  have hp5 : spokes G H p = 5 := by have := hTen p hp hp10; omega
  have hGrade (w : Fin 67) (hw : w ∈ H) : bareDegree G w ≤ 8 + (7 - spokes G H w) :=
    c.seven_grade_add_spokes hSpokes hSeven hTen (fun w hw hb => by have := hTop w hw; omega) hw
  obtain ⟨_, hpOutside, q, hqS, hq10, hq5⟩ := c.seven_ten_five_row hSpokes hTop hGrade hp hp10 hp5
  have hq := (mem_inter.mp hqS).2
  have hpq : Bare G p q := (mem_filter.mp (mem_inter.mp hqS).1).2
  obtain ⟨_, hqOutside, _⟩ := c.seven_ten_five_row hSpokes hTop hGrade hq hq10 hq5
  have hFew : bareContacts G H v ≤ 1 := by
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    have := hSeven v hv hv7
    omega
  have hMiss (w : Fin 67) (hw5 : spokes G H w = 5)
      (hOutside : ∀ x ∈ (H \ bareRow G w).erase w, bareContacts G (bareRow G w ∩ H) x = 2) :
      v ∈ bareRow G w := by
    by_contra hNot
    have hNe : v ≠ w := fun h => by rw [h] at hv7; omega
    have hV := hOutside v (mem_erase.mpr ⟨hNe, mem_sdiff.mpr ⟨hv, hNot⟩⟩)
    have hBound : bareContacts G (bareRow G w ∩ H) v ≤ bareContacts G H v :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  have hvp : Bare G p v := (mem_filter.mp (hMiss p hp5 hpOutside)).2
  have hvq : Bare G q v := (mem_filter.mp (hMiss q hq5 hqOutside)).2
  exact hpq.2 ⟨v, hvp.1.symm, hvq.1.symm⟩

#print axioms Context.seven_bare_grade_ten_spokes_le_four

end Erdos151.Order67.TwelveHighEleven
