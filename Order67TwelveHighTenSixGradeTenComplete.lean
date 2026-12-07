import Order67TwelveHighTenSixBudget
import Order67OrdinaryTerminalBudget
import Order67EightHighNineGrades
import Mathlib.Data.Finset.Powerset
import Order67ElevenHighTenRetainedDegree
import Order67TenAnchorLinkCaps

/-! At independence ten and twelve highs, the six-spoke cap excludes bare grade ten. -/


/- The marked row at a grade-ten high when every high has at most six spokes. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (spokes ten_grade_ten_spokes_le_five_of_low_grades)
open ManyHigh (bareRow bare_row_cut markedShortage)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.six_grade_ten_row_budget (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {p : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) :
    spokeDeficit G H (bareRow G p) 6 + markedShortage G H (bareRow G p) p ≤ 1 := by
  let I := bareRow G p
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ p
  have hI10 : I.card = 10 := hp10
  have hpI : p ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have hMark := c.marked_ten_budget hSpokes (by decide) hI hI10 (mem_sdiff.mpr ⟨hp, hpI⟩)
  have hWidth := (bare_row_cut (G := G) (H := H) p).1
  change (I ∩ H).card + spokes G H p = bareDegree G p at hWidth
  have hPart := card_sdiff_add_card_inter I H
  have hRetain : bareContacts G (I \ H) p = (I \ H).card := by
    change ((I \ H).filter (Bare G p)).card = _
    have hAll (v : Fin 67) (hv : v ∈ I \ H) : Bare G p v :=
      (mem_filter.mp (mem_sdiff.mp hv).1).2
    rw [filter_eq_self.mpr hAll]
  change spokeDeficit G H I 6 + markedShortage G H I p ≤ 1
  omega

open Classical in
theorem six_grade_ten_high_crossing_eq {p v : Fin 67} (hp : p ∈ H)
    (hv : v ∈ bareRow G p ∩ H) :
    bareContacts G ((H \ bareRow G p).erase p) v + 1 = bareContacts G H v := by
  let I := bareRow G p
  let Y := (H \ I).erase p
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ p
  have hOld : Bare G p v := (mem_filter.mp (mem_inter.mp hv).1).2
  have hSymm : Bare G v p :=
    ⟨hOld.1.symm, fun ⟨x, hxv, hxp⟩ => hOld.2 ⟨x, hxp, hxv⟩⟩
  have hParts : H.filter (Bare G v) = insert p (Y.filter (Bare G v)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzH, hvz⟩ := mem_filter.mp hz
      by_cases hzP : z = p
      · subst z; exact mem_insert_self _ _
      · have hzI : z ∉ I := fun hzI => hI (mem_inter.mp hv).1 hzI hvz.1.ne hvz.1
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hzP, mem_sdiff.mpr ⟨hzH, hzI⟩⟩, hvz⟩)
    · intro hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hp, hSymm⟩
      · obtain ⟨hzY, hvz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase hzY)).1, hvz⟩
  have hpNot : p ∉ Y.filter (Bare G v) := fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl
  change (Y.filter (Bare G v)).card + 1 = (H.filter (Bare G v)).card
  rw [hParts, card_insert_of_notMem hpNot]

open Classical in
theorem six_grade_ten_crossing_sum_lower {p : Fin 67} :
    2 * ((H \ bareRow G p).erase p).card ≤
      (∑ v ∈ bareRow G p ∩ H, bareContacts G ((H \ bareRow G p).erase p) v) +
        markedShortage G H (bareRow G p) p := by
  let I := bareRow G p
  let S := I ∩ H
  let Y := (H \ I).erase p
  have hEach (v : Fin 67) (_ : v ∈ Y) :
      2 ≤ bareContacts G S v + (2 - bareContacts G S v) := by omega
  have hSum := sum_le_sum (s := Y) hEach
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← sum_bareContacts_comm S Y] at hSum
  change 2 * Y.card ≤ (∑ v ∈ S, bareContacts G Y v) +
    ∑ v ∈ Y, (2 - bareContacts G S v)
  omega

open Classical in
theorem Context.six_grade_ten_neighbor_spokes_five (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {p q : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10)
    (hq : q ∈ bareRow G p ∩ H) (hq10 : bareDegree G q = 10) : spokes G H q = 5 := by
  have hQ := ten_grade_ten_spokes_le_five_of_low_grades c.many.fourFree c.many.no14
    c.ten c.many.lowGrade hq10
  have hBudget := c.six_grade_ten_row_budget hSpokes hp hp10
  have hTerm := single_le_sum (s := bareRow G p ∩ H) (f := fun v => 6 - spokes G H v)
    (fun _ _ => Nat.zero_le _) hq
  change 6 - spokes G H q ≤ spokeDeficit G H (bareRow G p) 6 at hTerm
  omega

open Classical in
theorem Context.six_adjacent_grade_ten_row_profile (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {p q : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10) (hp5 : spokes G H p = 5)
    (hq : q ∈ bareRow G p ∩ H) (hq10 : bareDegree G q = 10) :
    (∀ v ∈ (bareRow G p ∩ H).erase q, bareDegree G v = 9 ∧ spokes G H v = 6) ∧
      ∀ v ∈ (H \ bareRow G p).erase p, bareContacts G (bareRow G p ∩ H) v = 2 := by
  let I := bareRow G p
  let S := I ∩ H
  let Y := (H \ I).erase p
  let D := fun v => 6 - spokes G H v
  let K := bareContacts G Y
  have hq5 := c.six_grade_ten_neighbor_spokes_five hSpokes hp hp10 hq hq10
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hCut
  have hS5 : S.card = 5 := by omega
  have hS4 : (S.erase q).card = 4 := by rw [card_erase_of_mem hq, hS5]
  have hpI : p ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPart := card_sdiff_add_card_inter H I
  rw [inter_comm H I, c.twelve] at hPart
  change (H \ I).card + S.card = 12 at hPart
  have hY6 : Y.card = 6 := by
    change ((H \ I).erase p).card = 6
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hp, hpI⟩)]
    omega
  have hBudget := c.six_grade_ten_row_budget hSpokes hp hp10
  change (∑ v ∈ S, D v) + markedShortage G H I p ≤ 1 at hBudget
  have hqD : D q = 1 := by simp [D, hq5]
  have hSplit := sum_erase_add S D hq
  have hShort : markedShortage G H I p = 0 := by omega
  have hSix (v : Fin 67) (hv : v ∈ S.erase q) : spokes G H v = 6 := by
    have hvCap := hSpokes v (mem_inter.mp (mem_of_mem_erase hv)).2
    have hTerm := single_le_sum (s := S.erase q) (f := D) (fun _ _ => Nat.zero_le _) hv
    change 6 - spokes G H v ≤ _ at hTerm
    omega
  have hKq : K q = 4 := by
    have hCross := six_grade_ten_high_crossing_eq hp hq
    have hPart := (bare_row_cut (G := G) (H := H) q).1
    rw [(bare_row_cut (G := G) (H := H) q).2] at hPart
    change K q + 1 = bareContacts G H q at hCross
    omega
  have hK2 (v : Fin 67) (hv : v ∈ S.erase q) : K v ≤ 2 := by
    have hSixV := hSix v hv
    have hCap := (bare_degree_le_independence_number G v).trans c.ten.le
    have hNotTen : bareDegree G v ≠ 10 := fun h => (show ¬ spokes G H v ≤ 5 by omega)
      (ten_grade_ten_spokes_le_five_of_low_grades c.many.fourFree c.many.no14 c.ten c.many.lowGrade h)
    have hCross := six_grade_ten_high_crossing_eq hp (mem_of_mem_erase hv)
    have hPart := (bare_row_cut (G := G) (H := H) v).1
    rw [(bare_row_cut (G := G) (H := H) v).2] at hPart
    change K v + 1 = bareContacts G H v at hCross
    omega
  have hKUpper := sum_le_sum (s := S.erase q) hK2
  simp only [sum_const, smul_eq_mul, hS4] at hKUpper
  have hKSplit := sum_erase_add S K hq
  have hKLower := six_grade_ten_crossing_sum_lower (G := G) (H := H) (p := p)
  change 2 * Y.card ≤ (∑ v ∈ S, K v) + markedShortage G H I p at hKLower
  have hKExact : (∑ v ∈ S, K v) = 12 := by omega
  refine ⟨?_, ?_⟩
  · intro v hv
    have hSixV := hSix v hv
    have hUpper := hK2 v hv
    have hSum := sum_erase_add (S.erase q) K hv
    have hRest := sum_le_sum (s := (S.erase q).erase v) (fun w hw => hK2 w (mem_of_mem_erase hw))
    have hRest3 : ((S.erase q).erase v).card = 3 := by
      rw [card_erase_of_mem (show v ∈ S.erase q from hv), hS4]
    simp only [sum_const, smul_eq_mul, hRest3] at hRest
    have hCross := six_grade_ten_high_crossing_eq hp (mem_of_mem_erase hv)
    have hVPart := (bare_row_cut (G := G) (H := H) v).1
    rw [(bare_row_cut (G := G) (H := H) v).2] at hVPart
    change K v + 1 = bareContacts G H v at hCross
    exact ⟨by omega, hSixV⟩
  · intro v hv
    have hEvery (w : Fin 67) (hw : w ∈ Y) : 2 ≤ bareContacts G S w := by
      have hTerm := single_le_sum (s := Y) (f := fun w => 2 - bareContacts G S w)
        (fun _ _ => Nat.zero_le _) hw
      change 2 - bareContacts G S w ≤ markedShortage G H I p at hTerm
      omega
    have hRest := sum_le_sum (s := Y.erase v) (fun w hw => hEvery w (mem_of_mem_erase hw))
    have hRest5 : (Y.erase v).card = 5 := by rw [card_erase_of_mem (show v ∈ Y from hv), hY6]
    simp only [sum_const, smul_eq_mul, hRest5] at hRest
    have hSum := sum_erase_add Y (bareContacts G S) hv
    have hCross := sum_bareContacts_comm (G := G) S Y
    change (∑ w ∈ S, K w) = _ at hCross
    have hLower := hEvery v hv
    change bareContacts G S v = 2
    omega

#print axioms Context.six_grade_ten_row_budget
#print axioms Context.six_adjacent_grade_ten_row_profile

end
end Erdos151.Order67.TwelveHighTen

/- Grade-ten highs cannot be adjacent when all highs have at most six spokes. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective ten_bare_sum_add_grade_deficit_cap
  ten_centered_bare_sum_lower ten_grade_ten_neighbors_bare ten_grade_ten_spokes_le_five_of_low_grades
  ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs low_bare_contacts_after_enlargement
  retained_center_contact)
open ManyHigh (bareRow bare_row_cut)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem six_ten_reverse_bare {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwv, hwu⟩ => h.2 ⟨w, hwu, hwv⟩⟩

open Classical in
theorem Context.six_no_width_four_retaining_eight (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hu : u ∈ H \ I)
    (hWidth : (I ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (I \ H) u)
    (hKeep : 8 ≤ bareContacts G I u) : False := by
  let S := I ∩ H
  let D := fun v => 10 - bareDegree G v
  let E := fun v => 6 - spokes G H v
  have hFloor := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
    hI hI10 (mem_sdiff.mp hu).2 hKeep
  have hCap := ten_bare_sum_add_grade_deficit_cap c.ten c.many.lowGrade I
  change (∑ w ∈ I, bareDegree G w) + (∑ w ∈ S, D w) ≤ 5 * I.card + 5 * S.card at hCap
  change S.card ≤ 4 at hWidth
  have hS4 : S.card = 4 := by omega
  have hEach (v : Fin 67) (_ : v ∈ S) : 1 ≤ D v + E v := by
    have hMax := (bare_degree_le_independence_number G v).trans c.ten.le
    change 1 ≤ (10 - bareDegree G v) + (6 - spokes G H v)
    by_cases hv10 : bareDegree G v = 10
    · have hFive := ten_grade_ten_spokes_le_five_of_low_grades c.many.fourFree c.many.no14
        c.ten c.many.lowGrade hv10
      omega
    · omega
  have hSum := sum_le_sum (s := S) hEach
  simp only [sum_const, smul_eq_mul, mul_one, hS4, sum_add_distrib] at hSum
  have hBudget := c.marked_ten_budget hSpokes (by decide) hI hI10 hu
  simp only [show 7 - 6 = 1 by decide, one_mul] at hBudget
  change 63 + bareContacts G (I \ H) u + S.card + (∑ v ∈ S, E v) + _ ≤ 74 at hBudget
  omega

open Classical in
theorem Context.six_grade_nine_row_local_of_high_deficits (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {a : Fin 67}
    (ha : a ∈ H) (ha9 : bareDegree G a = 9) (ha6 : spokes G H a = 6)
    (hDeficit : 2 ≤ spokeDeficit G H (bareRow G a) 6) : OrdinaryLocal G (bareRow G a) := by
  let A := bareRow G a
  change 2 ≤ spokeDeficit G H A 6 at hDeficit
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ a
  have hA9 : A.card = 9 := ha9
  have hCut := (bare_row_cut (G := G) (H := H) a).1
  change (A ∩ H).card + spokes G H a = bareDegree G a at hCut
  have hA3 : (A ∩ H).card = 3 := by omega
  have hALow := card_sdiff_add_card_inter A H
  have hARetain : bareContacts G (A \ H) a = (A \ H).card := by
    change ((A \ H).filter (Bare G a)).card = _
    have hAll (v : Fin 67) (hv : v ∈ A \ H) : Bare G a v :=
      (mem_filter.mp (mem_sdiff.mp hv).1).2
    rw [filter_eq_self.mpr hAll]
  have hOld (v : Fin 67) (hv : v ∈ A) : Bare G a v := (mem_filter.mp hv).2
  by_contra hNot
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hA hNot
  have hI10 : I.card = 10 := by rw [hStep.size, hA9]
  have hChain : EnlargementChain A I 1 := .step hStep.size hStep.lost (.refl I)
  obtain ⟨haI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
  change A.card - 1 ≤ bareContacts G I a at hKeep
  have hLow := low_bare_contacts_after_enlargement (H := H) a hStep
  have hCount := enlargement_chain_high_count (H := H) hChain
  change (I ∩ H).card + ((A ∩ H) \ I).card ≤ (A ∩ H).card + 2 * 1 at hCount
  have haY : a ∈ H \ I := mem_sdiff.mpr ⟨ha, haI⟩
  by_cases hWidth : (I ∩ H).card ≤ 4
  · exact c.six_no_width_four_retaining_eight hSpokes hI hI10 haY hWidth (by omega) (by omega)
  · have hLost : ((A ∩ H) \ I).card = 0 := by omega
    have hKeepHigh := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    have hSub : A ∩ H ⊆ I ∩ H := fun w hw => mem_inter.mpr ⟨hKeepHigh hw, (mem_inter.mp hw).2⟩
    have hDef := sum_le_sum_of_subset_of_nonneg (f := fun v => 6 - spokes G H v) hSub
      (fun _ _ _ => Nat.zero_le _)
    change spokeDeficit G H A 6 ≤ spokeDeficit G H I 6 at hDef
    have hBudget := c.marked_ten_budget hSpokes (by decide) hI hI10 haY
    simp only [show 7 - 6 = 1 by decide, one_mul] at hBudget
    change 63 + bareContacts G (I \ H) a + (I ∩ H).card + spokeDeficit G H I 6 + _ ≤ 74
      at hBudget
    omega

open Classical in
theorem Context.six_grade_ten_highs_independent (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) :
    G.IsIndepSet (H.filter (fun v => bareDegree G v = 10) : Finset (Fin 67)) := by
  intro p hpS q hqS hpq hpqAdj
  obtain ⟨hp, hp10⟩ := mem_filter.mp hpS
  obtain ⟨hq, hq10⟩ := mem_filter.mp hqS
  have hpqBare := ten_grade_ten_neighbors_bare c.ten hp10 hpqAdj
  have hqpBare := six_ten_reverse_bare hpqBare
  let S := bareRow G p ∩ H
  let T := bareRow G q ∩ H
  have hqIn : q ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpqBare⟩, hq⟩
  have hpIn : p ∈ T := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hqpBare⟩, hp⟩
  have hp5 := c.six_grade_ten_neighbor_spokes_five hSpokes hq hq10 hpIn hp10
  have hq5 := c.six_grade_ten_neighbor_spokes_five hSpokes hp hp10 hqIn hq10
  obtain ⟨hSGrades, hSCross⟩ := c.six_adjacent_grade_ten_row_profile hSpokes hp hp10 hp5 hqIn hq10
  obtain ⟨hTGrades, hTCross⟩ := c.six_adjacent_grade_ten_row_profile hSpokes hq hq10 hq5 hpIn hp10
  have hDis : Disjoint S T := Finset.disjoint_left.mpr fun a haS haT =>
    hpqBare.2 ⟨a, (mem_filter.mp (mem_inter.mp haS).1).2.1.symm,
      (mem_filter.mp (mem_inter.mp haT).1).2.1.symm⟩
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hCut
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (S.erase q).card by
    rw [card_erase_of_mem hqIn]
    omega)
  obtain ⟨ha9, ha6⟩ := hSGrades a ha
  have haS := mem_of_mem_erase ha
  have haH := (mem_inter.mp haS).2
  have hap : Bare G a p := six_ten_reverse_bare (mem_filter.mp (mem_inter.mp haS).1).2
  have haT : a ∉ T := Finset.disjoint_left.mp hDis haS
  have haY : a ∈ (H \ bareRow G q).erase q :=
    mem_erase.mpr ⟨ne_of_mem_erase ha, mem_sdiff.mpr ⟨haH, fun h => haT (mem_inter.mpr ⟨h, haH⟩)⟩⟩
  let U := T.filter (Bare G a)
  have hU2 : U.card = 2 := hTCross a haY
  have hpU : p ∈ U := mem_filter.mpr ⟨hpIn, hap⟩
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (U.erase p).card by
    have hCard := card_erase_of_mem hpU
    omega)
  obtain ⟨hbT, hab⟩ := mem_filter.mp (mem_of_mem_erase hb)
  have hbH := (mem_inter.mp hbT).2
  have hbp : b ≠ p := ne_of_mem_erase hb
  obtain ⟨hb9, hb6⟩ := hTGrades b (mem_erase.mpr ⟨hbp, hbT⟩)
  let R := H.filter (Bare G a)
  have hR3 : R.card = 3 := by
    obtain ⟨hS, hK⟩ := bare_row_cut (G := G) (H := H) a
    change (bareRow G a ∩ H).card = R.card at hK
    omega
  have hUR : U ⊆ R := filter_subset_filter _ inter_subset_right
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (R \ U).card by
    have hCard := card_sdiff_of_subset hUR
    omega)
  obtain ⟨hxR, hxU⟩ := mem_sdiff.mp hx
  obtain ⟨hxH, hax⟩ := mem_filter.mp hxR
  have hxT : x ∉ T := fun h => hxU (mem_filter.mpr ⟨h, hax⟩)
  have hIold : G.IsIndepSet (bareRow G p) := bareNeighbors_independent G univ p
  have hxS : x ∉ S := fun h =>
    hIold (mem_inter.mp haS).1 (mem_inter.mp h).1 hax.1.ne hax.1
  have hxp : x ≠ p := fun h => hxT (h.symm ▸ hpIn)
  have hxq : x ≠ q := fun h => hxS (h.symm ▸ hqIn)
  have hxb : x ≠ b := fun h => hxT (h.symm ▸ hbT)
  have hxYp : x ∈ (H \ bareRow G p).erase p :=
    mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxH, fun h => hxS (mem_inter.mpr ⟨h, hxH⟩)⟩⟩
  have hxYq : x ∈ (H \ bareRow G q).erase q :=
    mem_erase.mpr ⟨hxq, mem_sdiff.mpr ⟨hxH, fun h => hxT (mem_inter.mpr ⟨h, hxH⟩)⟩⟩
  have hxBareHigh : 4 ≤ bareContacts G H x := by
    have hSF : (S.filter (Bare G x)).card = 2 := hSCross x hxYp
    have hTF : (T.filter (Bare G x)).card = 2 := hTCross x hxYq
    have hSFSub : S.filter (Bare G x) ⊆ H.filter (Bare G x) :=
      filter_subset_filter _ inter_subset_right
    have hTFSub : T.filter (Bare G x) ⊆ H.filter (Bare G x) :=
      filter_subset_filter _ inter_subset_right
    have hDisF := hDis.mono (filter_subset (Bare G x) S) (filter_subset (Bare G x) T)
    have hCard := card_le_card (union_subset hSFSub hTFSub)
    rw [card_union_of_disjoint hDisF, hSF, hTF] at hCard
    exact hCard
  have hxCap := (bare_degree_le_independence_number G x).trans c.ten.le
  have hx5 : spokes G H x ≤ 5 := by
    by_cases hx10 : bareDegree G x = 10
    · exact ten_grade_ten_spokes_le_five_of_low_grades c.many.fourFree c.many.no14 c.ten
        c.many.lowGrade hx10
    · obtain ⟨hWidth, hCount⟩ := bare_row_cut (G := G) (H := H) x
      omega
  let A := bareRow G a
  let W := A ∩ H
  have hA9 : A.card = 9 := ha9
  have hWS : W = {p, b, x} := by
    have hpW : p ∈ W := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hap⟩, hp⟩
    have hbW : b ∈ W := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hab⟩, hbH⟩
    have hxW : x ∈ W := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hax⟩, hxH⟩
    have hSub : ({p, b, x} : Finset (Fin 67)) ⊆ W :=
      insert_subset hpW (insert_subset hbW (singleton_subset_iff.mpr hxW))
    have hThree : ({p, b, x} : Finset (Fin 67)).card = 3 :=
      by simp [hbp.symm, hxp.symm, hxb.symm]
    have hCut := (bare_row_cut (G := G) (H := H) a).1
    change W.card + spokes G H a = bareDegree G a at hCut
    exact (eq_of_subset_of_card_le hSub (by omega)).symm
  have hpRest : p ∉ insert b ({x} : Finset (Fin 67)) := by simp [hbp.symm, hxp.symm]
  have hbRest : b ∉ ({x} : Finset (Fin 67)) := by simpa using hxb.symm
  have hDef : 2 ≤ spokeDeficit G H A 6 := by
    change 2 ≤ ∑ v ∈ W, (6 - spokes G H v)
    rw [hWS, sum_insert hpRest, sum_insert hbRest, sum_singleton]
    omega
  have hLocal := c.six_grade_nine_row_local_of_high_deficits hSpokes haH ha9 ha6 hDef
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ a
  have haA : a ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hACenter : bareContacts G A a = 9 := by
    change (A.filter (Bare G a)).card = 9
    have hAll (v : Fin 67) (hv : v ∈ A) : Bare G a v := (mem_filter.mp hv).2
    rw [filter_eq_self.mpr hAll, hA9]
  have hCharge := single_le_sum (s := univ \ A) (f := fun v => bareContacts G A v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, haA⟩)
  by_cases hx10 : bareDegree G x = 10
  · have hPure (v : Fin 67) (hv : v ∈ W) (z : Fin 67) (hz : G.Adj v z) : Bare G v z := by
      rw [hWS] at hv
      rcases mem_insert.mp hv with rfl | hv
      · exact ten_grade_ten_neighbors_bare c.ten hp10 hz
      rcases mem_insert.mp hv with rfl | hv
      · exact ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs c.many.fourFree
          c.many.no14 c.ten c.many.lowGrade c.twelve hbH hb9 hb6 hz
      obtain rfl := mem_singleton.mp hv
      exact ten_grade_ten_neighbors_bare c.ten hx10 hz
    have hDegree (v : Fin 67) (_ : v ∈ A) : G.degree v ≤ 13 := by
      simpa using c.many.no14 (G.neighborFinset v)
        (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.many.fourFree v)
    have hOrd := ordinary_local_deficit_private_excess_bound c.many.fourFree hA hLocal
      (show W ⊆ A from inter_subset_left) hPure hDegree
    have hDefSum := sum_le_sum_of_subset_of_nonneg (f := fun v => 13 - G.degree v)
      (show W ⊆ A from inter_subset_left) (fun _ _ _ => Nat.zero_le _)
    have hDefExact : (∑ v ∈ W, (13 - G.degree v)) = 10 := by
      rw [hWS, sum_insert hpRest, sum_insert hbRest, sum_singleton]
      have hpD := (pure_vertex_degree_eq_bare_degree (hPure p (by rw [hWS]; simp))).trans hp10
      have hbD := (pure_vertex_degree_eq_bare_degree (hPure b (by rw [hWS]; simp))).trans hb9
      have hxD := (pure_vertex_degree_eq_bare_degree (hPure x (by rw [hWS]; simp))).trans hx10
      omega
    have hW3 : W.card = 3 := by rw [hWS, card_insert_of_notMem hpRest, card_insert_of_notMem hbRest, card_singleton]
    omega
  · have hLow6 : (A \ H).card = 6 := by
      have hCut := card_sdiff_add_card_inter A H
      change (A \ H).card + W.card = A.card at hCut
      rw [hWS, card_insert_of_notMem hpRest, card_insert_of_notMem hbRest, card_singleton] at hCut
      omega
    have hLowSum := sum_le_sum (s := A \ H) (fun v hv => c.many.lowGrade v (mem_sdiff.mp hv).2)
    simp only [sum_const, smul_eq_mul, hLow6] at hLowSum
    have hSum := sum_sdiff (f := bareDegree G) (show A ∩ H ⊆ A from inter_subset_left)
    rw [sdiff_inter_self_left] at hSum
    change (∑ v ∈ A \ H, bareDegree G v) + (∑ v ∈ W, bareDegree G v) = _ at hSum
    rw [hWS, sum_insert hpRest, sum_insert hbRest, sum_singleton] at hSum
    have hFloor := effective_floor_at_local_nine c.many.fourFree c.many.no14 hA hLocal hA9
    change 52 ≤ effective G A at hFloor
    have hRaw := bareDegree_sum_eq_effective_add_excess hA
    change (∑ v ∈ A, bareDegree G v) = effective G A + _ at hRaw
    omega

open Classical in
theorem Context.six_grade_ten_spokes_le_four (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {p : Fin 67}
    (hp : p ∈ H) (hp10 : bareDegree G p = 10) : spokes G H p ≤ 4 := by
  have hFive := ten_grade_ten_spokes_le_five_of_low_grades c.many.fourFree c.many.no14
    c.ten c.many.lowGrade hp10
  by_contra! hLarge
  have hp5 : spokes G H p = 5 := by omega
  let A := bareRow G p
  let S := A ∩ H
  let Y := (H \ A).erase p
  let K := bareContacts G Y
  let D := fun v => 6 - spokes G H v
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hCut
  have hS5 : S.card = 5 := by omega
  have hpA : p ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPart := card_sdiff_add_card_inter H A
  rw [inter_comm H A, c.twelve] at hPart
  change (H \ A).card + S.card = 12 at hPart
  have hY6 : Y.card = 6 := by
    change ((H \ A).erase p).card = 6
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hp, hpA⟩)]
    omega
  have hInd := c.six_grade_ten_highs_independent hSpokes
  have hEach (v : Fin 67) (hv : v ∈ S) : K v ≤ 2 + D v := by
    obtain ⟨hvA, hvH⟩ := mem_inter.mp hv
    have hpv : Bare G p v := (mem_filter.mp hvA).2
    have hMax := (bare_degree_le_independence_number G v).trans c.ten.le
    have hNeTen : bareDegree G v ≠ 10 := fun hv10 =>
      hInd (mem_filter.mpr ⟨hp, hp10⟩) (mem_filter.mpr ⟨hvH, hv10⟩) hpv.1.ne hpv.1
    have hCross := six_grade_ten_high_crossing_eq hp hv
    have hV := (bare_row_cut (G := G) (H := H) v).1
    rw [(bare_row_cut (G := G) (H := H) v).2] at hV
    have hVC := hSpokes v hvH
    change K v + 1 = bareContacts G H v at hCross
    change K v ≤ 2 + (6 - spokes G H v)
    omega
  have hUpper := sum_le_sum (s := S) hEach
  simp only [sum_add_distrib, sum_const, smul_eq_mul, hS5] at hUpper
  have hBudget := c.six_grade_ten_row_budget hSpokes hp hp10
  change (∑ v ∈ S, D v) + ManyHigh.markedShortage G H A p ≤ 1 at hBudget
  have hLower := six_grade_ten_crossing_sum_lower (G := G) (H := H) (p := p)
  change 2 * Y.card ≤ (∑ v ∈ S, K v) + ManyHigh.markedShortage G H A p at hLower
  omega

open Classical in
theorem Context.six_grade_ten_five_six_spoke_neighbors (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {p : Fin 67}
    (hp : p ∈ H) (hp10 : bareDegree G p = 10) :
    5 ≤ ((bareRow G p ∩ H).filter (fun v => spokes G H v = 6)).card := by
  let A := bareRow G p
  let S := A ∩ H
  let B := S.filter (fun v => spokes G H v ≠ 6)
  have hFour := c.six_grade_ten_spokes_le_four hSpokes hp hp10
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hCut
  have hEach (v : Fin 67) (hv : v ∈ B) : 1 ≤ 6 - spokes G H v := by
    obtain ⟨hvS, hvNe⟩ := mem_filter.mp hv
    have hCap := hSpokes v (mem_inter.mp hvS).2
    omega
  have hLocal := sum_le_sum (s := B) hEach
  simp only [sum_const, smul_eq_mul, mul_one] at hLocal
  have hTotal := sum_le_sum_of_subset_of_nonneg (f := fun v => 6 - spokes G H v)
    (filter_subset (fun v => spokes G H v ≠ 6) S) (fun _ _ _ => Nat.zero_le _)
  change (∑ v ∈ B, (6 - spokes G H v)) ≤ spokeDeficit G H A 6 at hTotal
  have hBudget := c.six_grade_ten_row_budget hSpokes hp hp10
  change spokeDeficit G H A 6 + ManyHigh.markedShortage G H A p ≤ 1 at hBudget
  have hParts := card_filter_add_card_filter_not (s := S) (fun v => spokes G H v = 6)
  change (S.filter (fun v => spokes G H v = 6)).card + B.card = S.card at hParts
  change 5 ≤ (S.filter (fun v => spokes G H v = 6)).card
  omega

open Classical in
theorem Context.six_grade_ten_count_le_four (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) :
    (H.filter (fun v => bareDegree G v = 10)).card ≤ 4 := by
  let P := H.filter (fun v => bareDegree G v = 10)
  let Q := H.filter (fun v => spokes G H v = 6)
  have hPH : P ⊆ H := filter_subset _ _
  have hQH : Q ⊆ H := filter_subset _ _
  have hDis : Disjoint P Q := Finset.disjoint_left.mpr fun v hp hq => by
    have hFour := c.six_grade_ten_spokes_le_four hSpokes (hPH hp) (mem_filter.mp hp).2
    have hV6 := (mem_filter.mp hq).2
    omega
  have hCards := card_le_card (union_subset hPH hQH)
  rw [card_union_of_disjoint hDis, c.twelve] at hCards
  have hLow (p : Fin 67) (hp : p ∈ P) : 5 ≤ bareContacts G Q p := by
    have hFive := c.six_grade_ten_five_six_spoke_neighbors hSpokes (hPH hp) (mem_filter.mp hp).2
    have hEq : (bareRow G p ∩ H).filter (fun v => spokes G H v = 6) = Q.filter (Bare G p) := by
      ext v
      simp only [bareRow, Q, mem_filter, mem_inter, mem_univ, true_and]
      tauto
    rw [hEq] at hFive
    exact hFive
  have hUp (q : Fin 67) (hq : q ∈ Q) : bareContacts G P q ≤ 3 := by
    obtain ⟨hqH, hq6⟩ := mem_filter.mp hq
    have hCap := (bare_degree_le_independence_number G q).trans c.ten.le
    have hNe : bareDegree G q ≠ 10 := fun h =>
      (show ¬ spokes G H q ≤ 4 by omega) (c.six_grade_ten_spokes_le_four hSpokes hqH h)
    obtain ⟨hWidth, hK⟩ := bare_row_cut (G := G) (H := H) q
    have hSub : bareContacts G P q ≤ bareContacts G H q :=
      card_le_card (filter_subset_filter _ hPH)
    omega
  have hLower := sum_le_sum (s := P) hLow
  have hUpper := sum_le_sum (s := Q) hUp
  simp only [sum_const, smul_eq_mul] at hLower hUpper
  have hCross := sum_bareContacts_comm (G := G) P Q
  change P.card ≤ 4
  omega

#print axioms Context.six_grade_nine_row_local_of_high_deficits
#print axioms Context.six_grade_ten_highs_independent
#print axioms Context.six_grade_ten_spokes_le_four
#print axioms Context.six_grade_ten_five_six_spoke_neighbors
#print axioms Context.six_grade_ten_count_le_four

end
end Erdos151.Order67.TwelveHighTen

/- At most two highs can have bare grade ten when every high has at most six spokes. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (spokes ten_grade_ten_neighbors_bare)
open ManyHigh (bareRow bare_row_cut markedShortage)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem six_multiplicity_reverse_bare {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨w, hwb, hwa⟩ => h.2 ⟨w, hwa, hwb⟩⟩

open Classical in
theorem Context.six_grade_ten_triple_at_most_one (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {T : Finset (Fin 67)} (hT3 : T.card = 3)
    (hT : T ⊆ H.filter (fun v => bareDegree G v = 10))
    {a b : Fin 67} (ha : a ∈ H) (ha6 : spokes G H a = 6)
    (haT : ∀ v ∈ T, Bare G a v) (hbT : ∀ v ∈ T, Bare G b v) : a = b := by
  by_contra hab
  let A := bareRow G a
  let S := A ∩ H
  let D := fun v => 6 - spokes G H v
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ a
  have hTSub : T ⊆ S := fun v hv =>
    mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, haT v hv⟩, (mem_filter.mp (hT hv)).1⟩
  have hS3 := card_le_card hTSub
  have hCut := (bare_row_cut (G := G) (H := H) a).1
  change S.card + spokes G H a = bareDegree G a at hCut
  have hCap := (bare_degree_le_independence_number G a).trans c.ten.le
  have hNotTen : bareDegree G a ≠ 10 := fun h =>
    (show ¬ spokes G H a ≤ 4 by omega) (c.six_grade_ten_spokes_le_four hSpokes ha h)
  have ha9 : bareDegree G a = 9 := by omega
  have hA9 : A.card = 9 := ha9
  have hEq : T = S := eq_of_subset_of_card_le hTSub (by omega)
  have hEach (v : Fin 67) (hv : v ∈ T) : 2 ≤ D v := by
    obtain ⟨hvH, hv10⟩ := mem_filter.mp (hT hv)
    have hFour := c.six_grade_ten_spokes_le_four hSpokes hvH hv10
    change 2 ≤ 6 - spokes G H v
    omega
  have hDef := sum_le_sum (s := T) hEach
  simp only [sum_const, smul_eq_mul, hT3] at hDef
  have hLocal := c.six_grade_nine_row_local_of_high_deficits hSpokes ha ha9 ha6 (by
    change 2 ≤ ∑ v ∈ S, D v
    rw [← hEq]
    omega)
  have hPure (v : Fin 67) (hv : v ∈ T) (z : Fin 67) (hz : G.Adj v z) : Bare G v z :=
    ten_grade_ten_neighbors_bare c.ten (mem_filter.mp (hT hv)).2 hz
  have hDegree (v : Fin 67) (_ : v ∈ A) : G.degree v ≤ 13 := by
    simpa using c.many.no14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.many.fourFree v)
  have hOrd := ordinary_local_deficit_private_excess_bound c.many.fourFree hA hLocal
    (hTSub.trans inter_subset_left) hPure hDegree
  have hDegreeLower (v : Fin 67) (hv : v ∈ T) : 3 ≤ 13 - G.degree v := by
    have hd := (pure_vertex_degree_eq_bare_degree (hPure v hv)).trans (mem_filter.mp (hT hv)).2
    omega
  have hOrdCharge := sum_le_sum (s := T) hDegreeLower
  simp only [sum_const, smul_eq_mul, hT3] at hOrdCharge
  have hDefPart := sum_le_sum_of_subset_of_nonneg (f := fun v => 13 - G.degree v)
    (hTSub.trans inter_subset_left) (fun _ _ _ => Nat.zero_le _)
  have haNot : a ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hbNot : b ∉ A := by
    intro hbA
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.card by omega)
    have hbv := (hbT v hv).1
    exact hA hbA (mem_inter.mp (hTSub hv)).1 hbv.ne hbv
  have hAContact : bareContacts G A a = 9 := by
    change (A.filter (Bare G a)).card = 9
    have hAll (v : Fin 67) (hv : v ∈ A) : Bare G a v := (mem_filter.mp hv).2
    rw [filter_eq_self.mpr hAll, hA9]
  have hBContact : T.card ≤ bareContacts G A b := card_le_card (show T ⊆ A.filter (Bare G b) from
    fun v hv => mem_filter.mpr ⟨(mem_inter.mp (hTSub hv)).1, hbT v hv⟩)
  have hCenters : ({a, b} : Finset (Fin 67)) ⊆ univ \ A :=
    insert_subset (mem_sdiff.mpr ⟨mem_univ _, haNot⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ _, hbNot⟩))
  have hCenterCharge := sum_le_sum_of_subset_of_nonneg (f := fun w => bareContacts G A w - 2)
    hCenters (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (show a ∉ ({b} : Finset (Fin 67)) by simpa using hab), sum_singleton] at hCenterCharge
  omega

open Classical in
theorem Context.six_grade_ten_missing_center_at_most_one (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {p a b : Fin 67}
    (hp : p ∈ H) (hp10 : bareDegree G p = 10)
    (ha : a ∈ H) (ha6 : spokes G H a = 6) (hb : b ∈ H) (hb6 : spokes G H b = 6)
    (haMiss : ¬ Bare G p a) (hbMiss : ¬ Bare G p b)
    (haTwo : 2 ≤ bareContacts G (H.filter (fun v => bareDegree G v = 10)) a)
    (hbTwo : 2 ≤ bareContacts G (H.filter (fun v => bareDegree G v = 10)) b) : a = b := by
  by_contra hab
  let A := bareRow G p
  let S := A ∩ H
  let Y := (H \ A).erase p
  let P := H.filter (fun v => bareDegree G v = 10)
  let Q := fun w => 2 - bareContacts G S w
  have hI := c.six_grade_ten_highs_independent hSpokes
  have hDis : Disjoint S P := Finset.disjoint_left.mpr fun w hwS hwP => by
    have hpw := (mem_filter.mp (mem_inter.mp hwS).1).2.1
    exact hI (mem_filter.mpr ⟨hp, hp10⟩) hwP hpw.ne hpw
  have hOmitted {v : Fin 67} (hv : v ∈ H) (hv6 : spokes G H v = 6)
      (hMiss : ¬ Bare G p v) : v ∈ Y := by
    have hp4 := c.six_grade_ten_spokes_le_four hSpokes hp hp10
    have hvp : v ≠ p := fun h => (show spokes G H p ≠ 6 by omega) (h ▸ hv6)
    exact mem_erase.mpr ⟨hvp, mem_sdiff.mpr ⟨hv, fun h => hMiss (mem_filter.mp h).2⟩⟩
  have hMissUnit {v : Fin 67} (hv : v ∈ H) (hv6 : spokes G H v = 6)
      (hTwo : 2 ≤ bareContacts G P v) : 1 ≤ Q v := by
    have hCap := (bare_degree_le_independence_number G v).trans c.ten.le
    have hNe : bareDegree G v ≠ 10 := fun h =>
      (show ¬ spokes G H v ≤ 4 by omega) (c.six_grade_ten_spokes_le_four hSpokes hv h)
    obtain ⟨hWidth, hV⟩ := bare_row_cut (G := G) (H := H) v
    have hSSub : S.filter (Bare G v) ⊆ H.filter (Bare G v) :=
      filter_subset_filter _ inter_subset_right
    have hPSub : P.filter (Bare G v) ⊆ H.filter (Bare G v) :=
      filter_subset_filter _ (filter_subset _ _)
    have hFilters := hDis.mono (filter_subset (Bare G v) S) (filter_subset (Bare G v) P)
    have hCard := card_le_card (union_subset hSSub hPSub)
    rw [card_union_of_disjoint hFilters] at hCard
    change bareContacts G S v + bareContacts G P v ≤ bareContacts G H v at hCard
    change 1 ≤ 2 - bareContacts G S v
    omega
  have haUnit := hMissUnit ha ha6 haTwo
  have hbUnit := hMissUnit hb hb6 hbTwo
  have hPair : ({a, b} : Finset (Fin 67)) ⊆ Y :=
    insert_subset (hOmitted ha ha6 haMiss) (singleton_subset_iff.mpr (hOmitted hb hb6 hbMiss))
  have hSum := sum_le_sum_of_subset_of_nonneg (f := Q) hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (show a ∉ ({b} : Finset (Fin 67)) by simpa using hab), sum_singleton] at hSum
  change Q a + Q b ≤ markedShortage G H A p at hSum
  have hBudget := c.six_grade_ten_row_budget hSpokes hp hp10
  change spokeDeficit G H A 6 + markedShortage G H A p ≤ 1 at hBudget
  omega

open Classical in
theorem Context.six_grade_ten_count_le_two (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) :
    (H.filter (fun v => bareDegree G v = 10)).card ≤ 2 := by
  let P := H.filter (fun v => bareDegree G v = 10)
  let Q := H.filter (fun v => spokes G H v = 6)
  let N := fun v => P.filter (Bare G v)
  let Q₂ := Q.filter (fun v => (N v).card = 2)
  let Q₃ := Q.filter (fun v => (N v).card = 3)
  have hFour := c.six_grade_ten_count_le_four hSpokes
  change P.card ≤ 4 at hFour
  change P.card ≤ 2
  by_contra! hLarge
  have hPH : P ⊆ H := filter_subset _ _
  have hQH : Q ⊆ H := filter_subset _ _
  have hDis : Disjoint P Q := Finset.disjoint_left.mpr fun v hp hq => by
    have hv4 := c.six_grade_ten_spokes_le_four hSpokes (hPH hp) (mem_filter.mp hp).2
    have hv6 := (mem_filter.mp hq).2
    omega
  have hCards := card_le_card (union_subset hPH hQH)
  rw [card_union_of_disjoint hDis, c.twelve] at hCards
  have hN3 (v : Fin 67) (hv : v ∈ Q) : (N v).card ≤ 3 := by
    have hCap := (bare_degree_le_independence_number G v).trans c.ten.le
    have hv6 := (mem_filter.mp hv).2
    have hNe : bareDegree G v ≠ 10 := fun h =>
      (show ¬ spokes G H v ≤ 4 by omega) (c.six_grade_ten_spokes_le_four hSpokes (hQH hv) h)
    obtain ⟨hWidth, hV⟩ := bare_row_cut (G := G) (H := H) v
    have hSub := card_le_card (show N v ⊆ H.filter (Bare G v) from filter_subset_filter _ hPH)
    change (N v).card ≤ bareContacts G H v at hSub
    omega
  have hCross : (∑ v ∈ P, bareContacts G Q v) = ∑ v ∈ Q, (N v).card :=
    sum_bareContacts_comm (G := G) P Q
  have hLow (p : Fin 67) (hp : p ∈ P) : 5 ≤ bareContacts G Q p := by
    have hFive := c.six_grade_ten_five_six_spoke_neighbors hSpokes (hPH hp) (mem_filter.mp hp).2
    have hEq : (bareRow G p ∩ H).filter (fun v => spokes G H v = 6) = Q.filter (Bare G p) := by
      ext v
      simp only [bareRow, Q, mem_filter, mem_inter, mem_univ, true_and]
      tauto
    rw [hEq] at hFive
    exact hFive
  have hLower := sum_le_sum (s := P) hLow
  simp only [sum_const, smul_eq_mul, hCross] at hLower
  have hTriples : Q₃.card ≤ P.card.choose 3 := by
    rw [← card_powersetCard]
    apply card_le_card_of_injOn N
    · intro v hv
      exact mem_powersetCard.mpr ⟨filter_subset _ _, (mem_filter.mp hv).2⟩
    · intro a ha b hb heq
      obtain ⟨haQ, ha3⟩ := mem_filter.mp ha
      obtain ⟨_, _⟩ := mem_filter.mp hb
      exact c.six_grade_ten_triple_at_most_one hSpokes ha3
        (filter_subset (Bare G a) P) (hQH haQ) (mem_filter.mp haQ).2
        (fun v hv => (mem_filter.mp hv).2)
        (fun v hv => (mem_filter.mp (heq ▸ hv)).2)
  by_cases hP3 : P.card = 3
  · have h3Cap : Q₃.card ≤ 1 := by simpa [hP3] using hTriples
    let missing := fun v => P \ N v
    have hMissing (v : Fin 67) (hv : v ∈ Q₂) : (missing v).card = 1 := by
      have h2 := (mem_filter.mp hv).2
      change (P \ N v).card = 1
      rw [card_sdiff_of_subset (filter_subset _ _), hP3, h2]
    have h2Cap : Q₂.card ≤ 3 := by
      have hTo : Q₂.card ≤ (P.powersetCard 1).card := by
        apply card_le_card_of_injOn missing
        · intro v hv
          exact mem_powersetCard.mpr ⟨sdiff_subset, hMissing v hv⟩
        · intro a ha b hb heq
          obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (missing a).card by
            have hOne := hMissing a ha
            omega)
          have hpB : p ∈ missing b := heq ▸ hp
          obtain ⟨hpP, hpA⟩ := mem_sdiff.mp hp
          have hpNotB := (mem_sdiff.mp hpB).2
          obtain ⟨haQ, ha2⟩ := mem_filter.mp ha
          obtain ⟨hbQ, hb2⟩ := mem_filter.mp hb
          exact c.six_grade_ten_missing_center_at_most_one hSpokes (hPH hpP) (mem_filter.mp hpP).2
            (hQH haQ) (mem_filter.mp haQ).2 (hQH hbQ) (mem_filter.mp hbQ).2
            (fun h => hpA (mem_filter.mpr ⟨hpP, six_multiplicity_reverse_bare h⟩))
            (fun h => hpNotB (mem_filter.mpr ⟨hpP, six_multiplicity_reverse_bare h⟩))
            (by change 2 ≤ (N a).card; omega) (by change 2 ≤ (N b).card; omega)
      rw [card_powersetCard, hP3] at hTo
      exact hTo
    have hEach (v : Fin 67) (hv : v ∈ Q) :
        (N v).card ≤ 1 + (if (N v).card = 2 then 1 else 0) + if (N v).card = 3 then 2 else 0 := by
      have hCap := hN3 v hv
      split <;> split <;> omega
    have hUpper := sum_le_sum (s := Q) hEach
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hUpper
    change (∑ v ∈ Q, (N v).card) ≤ Q.card + Q₂.card + Q₃.card * 2 at hUpper
    omega
  · have hP4 : P.card = 4 := by omega
    have h3Cap : Q₃.card ≤ 4 := by simpa [hP4] using hTriples
    have hEach (v : Fin 67) (hv : v ∈ Q) :
        (N v).card ≤ 2 + if (N v).card = 3 then 1 else 0 := by
      have hCap := hN3 v hv
      split <;> omega
    have hUpper := sum_le_sum (s := Q) hEach
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hUpper
    change (∑ v ∈ Q, (N v).card) ≤ Q.card * 2 + Q₃.card at hUpper
    have hQ8 : Q.card = 8 := by omega
    have hCover : P ∪ Q = H := eq_of_subset_of_card_le (union_subset hPH hQH) (by
      rw [card_union_of_disjoint hDis, c.twelve, hP4, hQ8])
    have hI := c.six_grade_ten_highs_independent hSpokes
    have hSix (p : Fin 67) (hp : p ∈ P) : 6 ≤ bareContacts G Q p := by
      have hp10 := (mem_filter.mp hp).2
      have hp4 := c.six_grade_ten_spokes_le_four hSpokes (hPH hp) hp10
      have hK := (bare_row_cut (G := G) (H := H) p).1
      have hSub : bareRow G p ∩ H ⊆ Q.filter (Bare G p) := by
        intro v hv
        obtain ⟨hvA, hvH⟩ := mem_inter.mp hv
        have hpv := (mem_filter.mp hvA).2
        have hvU : v ∈ P ∪ Q := hCover.symm ▸ hvH
        have hvQ : v ∈ Q := (mem_union.mp hvU).resolve_left (fun h => hI hp h hpv.1.ne hpv.1)
        exact mem_filter.mpr ⟨hvQ, hpv⟩
      have hBound := card_le_card hSub
      change (bareRow G p ∩ H).card ≤ bareContacts G Q p at hBound
      omega
    have hDemand := sum_le_sum (s := P) hSix
    simp only [sum_const, smul_eq_mul, hCross] at hDemand
    omega

#print axioms Context.six_grade_ten_triple_at_most_one
#print axioms Context.six_grade_ten_missing_center_at_most_one
#print axioms Context.six_grade_ten_count_le_two

end
end Erdos151.Order67.TwelveHighTen

/- Ordinary low-neighbor bounds for the high spokes of a grade-ten center. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective tenExtraNeighbors ten_bare_sum_cap_of_low_grades
  ten_centered_bare_sum_lower ten_extra_low_neighbor_partition ten_bare_row_with_extras
  ten_bare_union_low_extras_width ten_extra_pair_independent low_bare_contacts_after_enlargement
  ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs step_high_bound)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem bare_contacts_drop_at_most_one (v : Fin 67) {I J : Finset (Fin 67)}
    (hStep : OrdinaryEnlargementStep G I J) :
    bareContacts G I v - 1 ≤ bareContacts G J v := by
  let C := I.filter (Bare G v)
  have hLost : C \ J ⊆ I \ J :=
    fun w hw => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, (mem_sdiff.mp hw).2⟩
  have hKept : C ∩ J ⊆ J.filter (Bare G v) :=
    fun w hw => mem_filter.mpr ⟨(mem_inter.mp hw).2, (mem_filter.mp (mem_inter.mp hw).1).2⟩
  have hLose := (card_le_card hLost).trans hStep.lost
  have hRetain : (C ∩ J).card ≤ bareContacts G J v := card_le_card hKept
  have hPart := card_sdiff_add_card_inter C J
  change C.card - 1 ≤ bareContacts G J v
  omega

open Classical in
private theorem omitted_of_positive_bare_contacts
    {I : Finset (Fin 67)} {v : Fin 67} (hI : G.IsIndepSet I)
    (hPos : 0 < bareContacts G I v) : v ∉ I := by
  intro hv
  change 0 < (I.filter (Bare G v)).card at hPos
  obtain ⟨w, hw⟩ := card_pos.mp hPos
  obtain ⟨hwI, hvw⟩ := mem_filter.mp hw
  exact hI hv hwI hvw.1.ne hvw.1

open Classical in
theorem Context.ten_bare_sum_grade_ten_count_cap (c : Context G H) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 4 * (I ∩ H).card +
      ((I ∩ H).filter (fun v => bareDegree G v = 10)).card := by
  let S := I ∩ H
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.many.lowGrade v (mem_sdiff.mp hv).2)
  simp only [sum_const, smul_eq_mul] at hLow
  have hEach (v : Fin 67) (_ : v ∈ S) : bareDegree G v ≤ 9 + if bareDegree G v = 10 then 1 else 0 := by
    have hMax := (bare_degree_le_independence_number G v).trans c.ten.le
    split <;> omega
  have hHigh := sum_le_sum (s := S) hEach
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hHigh
  have hSum := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSum
  have hSize := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hSize
  change (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 4 * S.card +
    (S.filter (fun v => bareDegree G v = 10)).card
  omega

open Classical in
theorem Context.six_selected_grade_ten_spoke_cost (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (I : Finset (Fin 67)) :
    2 * ((I ∩ H).filter (fun v => bareDegree G v = 10)).card ≤ spokeDeficit G H I 6 := by
  let P := (I ∩ H).filter (fun v => bareDegree G v = 10)
  have hEach (v : Fin 67) (hv : v ∈ P) : 2 ≤ 6 - spokes G H v := by
    obtain ⟨hvI, hv10⟩ := mem_filter.mp hv
    have hCap := c.six_grade_ten_spokes_le_four hSpokes (mem_inter.mp hvI).2 hv10
    omega
  have hSum := sum_le_sum (s := P) hEach
  simp only [sum_const, smul_eq_mul] at hSum
  have hMon := sum_le_sum_of_subset_of_nonneg (f := fun v => 6 - spokes G H v)
    (show P ⊆ I ∩ H from filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  change _ ≤ spokeDeficit G H I 6 at hMon
  change 2 * P.card ≤ spokeDeficit G H I 6
  omega

open Classical in
theorem Context.ten_no_width_three_retaining_five (c : Context G H)
    {I : Finset (Fin 67)} {v : Fin 67} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hv : v ∉ I) (hWidth : (I ∩ H).card ≤ 3) (hKeep : 5 ≤ bareContacts G I v) : False := by
  have hFloor := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten hI hI10 hv hKeep
  have hCap := ten_bare_sum_cap_of_low_grades c.ten c.many.lowGrade I
  omega

open Classical in
theorem Context.six_low_degree_le_ten_of_five_spokes_and_small_grade (c : Context G H)
    {v : Fin 67} (hv5 : spokes G H v = 5) (hvRange : 6 ≤ bareDegree G v ∧ bareDegree G v ≤ 7) :
    ordinaryContacts G (lows H) v ≤ 10 := by
  let E := tenExtraNeighbors G v ∩ lows H
  have hTri : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro T hTE hT
    exact c.many.fourFree _ (hT.insert (a := v) fun w hw =>
      (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_inter.mp (hTE hw)).1).1)
  have hSmall (T : Finset (Fin 67)) (hTE : T ⊆ E) (hT : G.IsIndepSet T) : T.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨X, hXT, hX3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hXE := hXT.trans hTE
    let I := (univ.filter (Bare G v)) ∪ X
    obtain ⟨hI, hSize, hvI, _, hKeep, _⟩ := ten_bare_row_with_extras (H := H) v
      (hXE.trans inter_subset_left) (hT.mono (coe_subset.mpr hXT))
    change G.IsIndepSet I at hI
    change I.card = bareDegree G v + X.card at hSize
    change v ∉ I at hvI
    change bareContacts G I v = bareDegree G v at hKeep
    have hWidth := ten_bare_union_low_extras_width (G := G) v (hXE.trans inter_subset_right)
    change (I ∩ H).card = bareContacts G H v at hWidth
    obtain ⟨hRow, hCross⟩ := bare_row_cut (G := G) (H := H) v
    by_cases hv7 : bareDegree G v = 7
    · exact c.ten_no_width_three_retaining_five hI (by omega) hvI (by omega) (by omega)
    · have hI9 : I.card = 9 := by omega
      have hLocal : OrdinaryLocal G I := by
        by_contra hNot
        obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
        have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
        have hHigh := step_high_bound (H := H) hStep
        have hKeepStep := bare_contacts_drop_at_most_one v hStep
        have hvJ := omitted_of_positive_bare_contacts hJ
          (by omega : 0 < bareContacts G J v)
        exact c.ten_no_width_three_retaining_five hJ hJ10 hvJ (by omega) (by omega)
      have hFloor := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
      change 52 ≤ effective G I at hFloor
      have hRaw := bareDegree_sum_eq_effective_add_excess hI
      change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
      have hCap := ten_bare_sum_cap_of_low_grades c.ten c.many.lowGrade I
      omega
  have hE5 := triangleFree_independentTwo_card_le_five hTri hSmall
  have hParts := ten_extra_low_neighbor_partition (G := G) (H := H) v
  change spokes G H v + E.card = _ at hParts
  omega

open Classical in
private theorem low_extras_card_le_two_of_adjacent
    (c : Context G H) {v : Fin 67}
    (hPair : ∀ x ∈ tenExtraNeighbors G v ∩ lows H, ∀ y ∈ tenExtraNeighbors G v ∩ lows H,
      x ≠ y → G.Adj x y) : (tenExtraNeighbors G v ∩ lows H).card ≤ 2 := by
  by_contra! hLarge
  obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq
    (show 3 ≤ (tenExtraNeighbors G v ∩ lows H).card by omega)
  have hClique : G.IsNClique 3 T := ⟨fun x hx y hy hNe => hPair x (hT hx) y (hT hy) hNe, hT3⟩
  exact c.many.fourFree _ (hClique.insert (a := v) fun w hw =>
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (mem_inter.mp (hT hw)).1).1)

open Classical in
theorem Context.six_low_degree_le_eight_of_six_spokes_and_grade_seven (c : Context G H)
    {v : Fin 67} (hv6 : spokes G H v = 6) (hv7 : bareDegree G v = 7) :
    ordinaryContacts G (lows H) v ≤ 8 := by
  have hCap := low_extras_card_le_two_of_adjacent (G := G) (H := H) c (v := v) (by
    intro x hx y hy hxy
    by_contra hMiss
    let X : Finset (Fin 67) := {x, y}
    let I := (univ.filter (Bare G v)) ∪ X
    have hX2 : X.card = 2 := by simp [X, hxy]
    have hXE : X ⊆ tenExtraNeighbors G v ∩ lows H :=
      insert_subset hx (singleton_subset_iff.mpr hy)
    obtain ⟨hI, hSize, hvI, _, hKeep, _⟩ := ten_bare_row_with_extras (H := H) v
      (hXE.trans inter_subset_left) (ten_extra_pair_independent hMiss)
    change G.IsIndepSet I at hI
    change I.card = bareDegree G v + X.card at hSize
    change v ∉ I at hvI
    change bareContacts G I v = bareDegree G v at hKeep
    have hWidth := ten_bare_union_low_extras_width (G := G) v (hXE.trans inter_subset_right)
    change (I ∩ H).card = bareContacts G H v at hWidth
    obtain ⟨hRow, hCross⟩ := bare_row_cut (G := G) (H := H) v
    have hI9 : I.card = 9 := by omega
    have hLocal : OrdinaryLocal G I := by
      by_contra hNot
      obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
      have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
      have hHigh := step_high_bound (H := H) hStep
      have hKeepStep := bare_contacts_drop_at_most_one v hStep
      have hvJ := omitted_of_positive_bare_contacts hJ
        (by omega : 0 < bareContacts G J v)
      exact c.ten_no_width_three_retaining_five hJ hJ10 hvJ (by omega) (by omega)
    have hFloor := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
    change 52 ≤ effective G I at hFloor
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
    have hCap := ten_bare_sum_cap_of_low_grades c.ten c.many.lowGrade I
    omega)
  have hParts := ten_extra_low_neighbor_partition (G := G) (H := H) v
  omega

open Classical in
theorem Context.six_low_degree_eq_six_of_six_spokes_and_grade_eight (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {v : Fin 67} (hv : v ∈ H) (hv6 : spokes G H v = 6) (hv8 : bareDegree G v = 8) :
    ordinaryContacts G (lows H) v = 6 := by
  let E := tenExtraNeighbors G v ∩ lows H
  have hParts := ten_extra_low_neighbor_partition (G := G) (H := H) v
  change spokes G H v + E.card = _ at hParts
  by_contra hNe
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < E.card by omega)
  let X : Finset (Fin 67) := {x}
  let I := (univ.filter (Bare G v)) ∪ X
  have hXE : X ⊆ E := singleton_subset_iff.mpr hx
  have hX : G.IsIndepSet X := by simp [X]
  obtain ⟨hI, hSize, hvI, hKeepLow, hKeep, _⟩ := ten_bare_row_with_extras (H := H) v
    (hXE.trans inter_subset_left) hX
  change G.IsIndepSet I at hI
  change I.card = bareDegree G v + X.card at hSize
  change v ∉ I at hvI
  change bareContacts G I v = bareDegree G v at hKeep
  change bareContacts G (I \ H) v = spokes G H v at hKeepLow
  have hWidth := ten_bare_union_low_extras_width (G := G) v (hXE.trans inter_subset_right)
  change (I ∩ H).card = bareContacts G H v at hWidth
  obtain ⟨hRow, hCross⟩ := bare_row_cut (G := G) (H := H) v
  have hI9 : I.card = 9 := by
    simp only [X, card_singleton] at hSize
    omega
  have hNoLocal : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.many.fourFree c.many.no14 hI hLocal hI9
    change 52 ≤ effective G I at hFloor
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ w ∈ I, bareDegree G w) = effective G I + _ at hRaw
    have hCap := ten_bare_sum_cap_of_low_grades c.ten c.many.lowGrade I
    have hCharge := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNoLocal
  have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
  have hHigh := step_high_bound (H := H) hStep
  have hKeepStep := bare_contacts_drop_at_most_one v hStep
  have hKeepLowStep := low_bare_contacts_after_enlargement (H := H) v hStep
  have hvJ := omitted_of_positive_bare_contacts hJ
    (by omega : 0 < bareContacts G J v)
  by_cases hJWidth : (J ∩ H).card ≤ 3
  · exact c.ten_no_width_three_retaining_five hJ hJ10 hvJ hJWidth (by omega)
  · have hFloor := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
      hJ hJ10 hvJ (by omega : 7 ≤ bareContacts G J v)
    have hSum := c.ten_bare_sum_grade_ten_count_cap J
    have hCost := c.six_selected_grade_ten_spoke_cost hSpokes J
    have hMark := c.marked_ten_budget hSpokes (by decide) hJ hJ10 (mem_sdiff.mpr ⟨hv, hvJ⟩)
    simp only [show 7 - 6 = 1 by decide, one_mul] at hMark
    change 63 + bareContacts G (J \ H) v + (J ∩ H).card + spokeDeficit G H J 6 + _ ≤ 74
      at hMark
    omega

open Classical in
theorem Context.six_spoke_grade_nine_mate_uses_both_grade_tens (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {p v : Fin 67} (hp : p ∈ H) (hp10 : bareDegree G p = 10)
    (hv : v ∈ H) (hv6 : spokes G H v = 6) (hv9 : bareDegree G v = 9) (hvp : Bare G v p) :
    (H.filter (fun w => bareDegree G w = 10)).card = 2 ∧
      H.filter (fun w => bareDegree G w = 10) ⊆ bareRow G v ∩ H := by
  let A := bareRow G v
  let S := A ∩ H
  let T := S.filter (fun w => bareDegree G w = 10)
  let P := H.filter (fun w => bareDegree G w = 10)
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ v
  have hA9 : A.card = 9 := hv9
  have hpS : p ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvp⟩, hp⟩
  have hp4 := c.six_grade_ten_spokes_le_four hSpokes hp hp10
  have hDebt : 2 ≤ spokeDeficit G H A 6 := by
    have hTerm := single_le_sum (s := S) (f := fun w => 6 - spokes G H w)
      (fun _ _ => Nat.zero_le _) hpS
    change 6 - spokes G H p ≤ spokeDeficit G H A 6 at hTerm
    omega
  have hLocal := c.six_grade_nine_row_local_of_high_deficits hSpokes hv hv9 hv6 hDebt
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  change S.card + spokes G H v = bareDegree G v at hCut
  have hvA : v ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hContacts : bareContacts G A v = 9 := by
    change (A.filter (Bare G v)).card = 9
    have hAll (w : Fin 67) (hw : w ∈ A) : Bare G v w := (mem_filter.mp hw).2
    rw [filter_eq_self.mpr hAll, hA9]
  have hCharge := single_le_sum (s := univ \ A) (f := fun w => bareContacts G A w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvA⟩)
  have hFloor := effective_floor_at_local_nine c.many.fourFree c.many.no14 hA hLocal hA9
  change 52 ≤ effective G A at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hA
  change (∑ w ∈ A, bareDegree G w) = effective G A + _ at hRaw
  have hCap := c.ten_bare_sum_grade_ten_count_cap A
  change (∑ w ∈ A, bareDegree G w) ≤ 5 * A.card + 4 * S.card + T.card at hCap
  have hTwo := c.six_grade_ten_count_le_two hSpokes
  change P.card ≤ 2 at hTwo
  have hTSub : T ⊆ P := filter_subset_filter _ inter_subset_right
  have hEqual := eq_of_subset_of_card_le hTSub (by omega)
  have hTCard := card_le_card hTSub
  refine ⟨by change P.card = 2; omega, ?_⟩
  change P ⊆ S
  rw [← hEqual]
  exact filter_subset _ _

open Classical in
theorem Context.six_five_spoke_low_degree_bonus (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {v : Fin 67}
    (hv5 : spokes G H v = 5) (hvB : 6 ≤ bareDegree G v ∧ bareDegree G v ≤ 9) :
    ordinaryContacts G (lows H) v + 2 * (bareDegree G v - 6) ≤ 12 ∧
      (bareDegree G v = 9 → ordinaryContacts G (lows H) v = 5) := by
  let E := tenExtraNeighbors G v ∩ lows H
  have hParts := ten_extra_low_neighbor_partition (G := G) (H := H) v
  change spokes G H v + E.card = _ at hParts
  have hNine (hv9 : bareDegree G v = 9) : ordinaryContacts G (lows H) v = 5 := by
    by_contra hNe
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < E.card by omega)
    let X : Finset (Fin 67) := {x}
    let I := univ.filter (Bare G v) ∪ X
    have hXE : X ⊆ E := singleton_subset_iff.mpr hx
    have hX : G.IsIndepSet X := by simp [X]
    obtain ⟨hI, hSize, hvI, _, hKeep, _⟩ := ten_bare_row_with_extras (H := H) v
      (hXE.trans inter_subset_left) hX
    change G.IsIndepSet I at hI
    change I.card = bareDegree G v + X.card at hSize
    change v ∉ I at hvI
    change bareContacts G I v = bareDegree G v at hKeep
    have hI10 : I.card = 10 := by
      simp only [X, card_singleton] at hSize
      omega
    have hWidth := ten_bare_union_low_extras_width (G := G) v (hXE.trans inter_subset_right)
    change (I ∩ H).card = bareContacts G H v at hWidth
    obtain ⟨hRow, hCross⟩ := bare_row_cut (G := G) (H := H) v
    have hFloor := ten_centered_bare_sum_lower c.many.fourFree c.many.no14 c.ten
      hI hI10 hvI (by omega : 9 ≤ bareContacts G I v)
    have hCap := c.ten_bare_sum_grade_ten_count_cap I
    have hTwo := c.six_grade_ten_count_le_two hSpokes
    have hSub : ((I ∩ H).filter (fun w => bareDegree G w = 10)).card ≤
        (H.filter (fun w => bareDegree G w = 10)).card :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    omega
  refine ⟨?_, hNine⟩
  by_cases hvLarge : 8 ≤ bareDegree G v
  · by_cases hv9 : bareDegree G v = 9
    · have hEq := hNine hv9
      omega
    · have hv8 : bareDegree G v = 8 := by omega
      have hCap := low_extras_card_le_two_of_adjacent (G := G) (H := H) c (v := v) (by
        intro x hx y hy hxy
        by_contra hMiss
        let X : Finset (Fin 67) := {x, y}
        let I := univ.filter (Bare G v) ∪ X
        have hX2 : X.card = 2 := by simp [X, hxy]
        have hXE : X ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
        obtain ⟨hI, hSize, hvI, _, hKeep, _⟩ := ten_bare_row_with_extras (H := H) v
          (hXE.trans inter_subset_left) (ten_extra_pair_independent hMiss)
        change G.IsIndepSet I at hI
        change I.card = bareDegree G v + X.card at hSize
        change v ∉ I at hvI
        change bareContacts G I v = bareDegree G v at hKeep
        have hWidth := ten_bare_union_low_extras_width (G := G) v (hXE.trans inter_subset_right)
        change (I ∩ H).card = bareContacts G H v at hWidth
        obtain ⟨hRow, hCross⟩ := bare_row_cut (G := G) (H := H) v
        exact c.ten_no_width_three_retaining_five hI (by omega) hvI (by omega) (by omega))
      change E.card ≤ 2 at hCap
      omega
  · have hCap := c.six_low_degree_le_ten_of_five_spokes_and_small_grade hv5 ⟨hvB.1, by omega⟩
    omega

open Classical in
theorem Context.six_six_spoke_low_degree_bonus (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {v : Fin 67}
    (hv : v ∈ H) (hv6 : spokes G H v = 6) (hvB : 7 ≤ bareDegree G v ∧ bareDegree G v ≤ 9) :
    ordinaryContacts G (lows H) v + 2 * (bareDegree G v - 7) ≤
      8 + if bareDegree G v = 9 then 2 else 0 := by
  by_cases hv9 : bareDegree G v = 9
  · have hPure (w : Fin 67) (hw : G.Adj v w) : Bare G v w :=
      ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs c.many.fourFree
        c.many.no14 c.ten c.many.lowGrade c.twelve hv hv9 hv6 hw
    have hEq : (lows H).filter (G.Adj v) = (lows H).filter (Bare G v) := by
      ext w
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, hPure w h.2⟩, fun h => ⟨h.1, h.2.1⟩⟩
    have hOrd : ordinaryContacts G (lows H) v = spokes G H v := congrArg card hEq
    simp only [hv9, if_true]
    omega
  · by_cases hv8 : bareDegree G v = 8
    · have hOrd := c.six_low_degree_eq_six_of_six_spokes_and_grade_eight hSpokes hv hv6 hv8
      simp only [hv9, if_false]
      omega
    · have hv7 : bareDegree G v = 7 := by omega
      have hOrd := c.six_low_degree_le_eight_of_six_spokes_and_grade_seven hv6 hv7
      simp only [hv9, if_false]
      omega

#print axioms Context.ten_bare_sum_grade_ten_count_cap
#print axioms Context.six_low_degree_le_ten_of_five_spokes_and_small_grade
#print axioms Context.six_low_degree_le_eight_of_six_spokes_and_grade_seven
#print axioms Context.six_low_degree_eq_six_of_six_spokes_and_grade_eight
#print axioms Context.six_spoke_grade_nine_mate_uses_both_grade_tens
#print axioms Context.six_five_spoke_low_degree_bonus
#print axioms Context.six_six_spoke_low_degree_bonus

end
end Erdos151.Order67.TwelveHighTen

/- The ordinary and bare crossing counts exclude the remaining grade-ten highs. -/
namespace Erdos151.Order67.TwelveHighTen

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs)
open ManyHigh (bareRow bare_row_cut markedShortage)
open AtMostFiveHigh (ordinaryContacts)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem six_complete_reverse_bare {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨w, hwb, hwa⟩ => h.2 ⟨w, hwa, hwb⟩⟩

open Classical in
private theorem Context.six_grade_ten_row_tallies (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {p : Fin 67}
    (hp : p ∈ H) (hp10 : bareDegree G p = 10) :
    let A := bareRow G p
    let S := A ∩ H
    let Y := (H \ A).erase p
    let T := S.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)
    let E := S.filter (fun v => spokes G H v ≠ 6)
    let K := ∑ v ∈ S, bareContacts G Y v
    let L := ∑ v ∈ S, ordinaryContacts G (lows H) v
    6 ≤ S.card ∧ E.card ≤ 1 ∧
      14 * S.card + T.card ≤ L + 50 ∧
      L + 2 * K ≤ 8 * S.card + 2 * T.card + 4 * E.card ∧
      2 * spokes G H p + 1 + E.card ≤ K ∧
      (∀ z ∈ Y, 2 * spokes G H p + 1 + E.card + (bareContacts G S z - 2) ≤ K) ∧
      ¬ (S.card = 6 ∧ T.card = 2 ∧ E.card = 1) := by
  let A := bareRow G p
  let S := A ∩ H
  let Y := (H \ A).erase p
  let T := S.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)
  let E := S.filter (fun v => spokes G H v ≠ 6)
  let K := fun v => bareContacts G Y v
  let L := fun v => ordinaryContacts G (lows H) v
  let D := fun v => 6 - spokes G H v
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ p
  have hA10 : A.card = 10 := hp10
  have hp4 := c.six_grade_ten_spokes_le_four hSpokes hp hp10
  have hWidth := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hWidth
  have hS6 : 6 ≤ S.card := by omega
  have hpA : p ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPart := card_sdiff_add_card_inter H A
  rw [inter_comm H A, c.twelve] at hPart
  change (H \ A).card + S.card = 12 at hPart
  have hY : Y.card = spokes G H p + 1 := by
    change ((H \ A).erase p).card = _
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hp, hpA⟩)]
    omega
  have hBudget := c.six_grade_ten_row_budget hSpokes hp hp10
  change (∑ v ∈ S, D v) + markedShortage G H A p ≤ 1 at hBudget
  have hType (v : Fin 67) (hv : v ∈ S) : spokes G H v = 5 ∨ spokes G H v = 6 := by
    have hTerm := single_le_sum (s := S) (f := D) (fun _ _ => Nat.zero_le _) hv
    change 6 - spokes G H v ≤ _ at hTerm
    have hCap := hSpokes v (mem_inter.mp hv).2
    omega
  have hSpokeCharge : (∑ v ∈ S, D v) = E.card := by
    have hEq (v : Fin 67) (hv : v ∈ S) : D v = if spokes G H v ≠ 6 then 1 else 0 := by
      rcases hType v hv with h | h <;> simp [D, h]
    rw [sum_congr rfl hEq, ← sum_filter]
    simp [E]
  have hE1 : E.card ≤ 1 := by omega
  have hInd := c.six_grade_ten_highs_independent hSpokes
  have hSpokeGrade (v : Fin 67) (hv : v ∈ S) :
      spokes G H v + K v + 1 = bareDegree G v ∧ bareDegree G v ≤ 9 := by
    obtain ⟨hvA, hvH⟩ := mem_inter.mp hv
    have hpv : Bare G p v := (mem_filter.mp hvA).2
    have hNotTen : bareDegree G v ≠ 10 := fun h =>
      hInd (mem_filter.mpr ⟨hp, hp10⟩) (mem_filter.mpr ⟨hvH, h⟩) hpv.1.ne hpv.1
    have hCap := (bare_degree_le_independence_number G v).trans c.ten.le
    obtain ⟨hCut, hCount⟩ := bare_row_cut (G := G) (H := H) v
    have hCross := six_grade_ten_high_crossing_eq hp hv
    change K v + 1 = bareContacts G H v at hCross
    exact ⟨by omega, by omega⟩
  have hPure (v : Fin 67) (hv : v ∈ T) (w : Fin 67) (hw : G.Adj v w) : Bare G v w := by
    obtain ⟨hvS, hv9, hv6⟩ := mem_filter.mp hv
    exact ten_grade_nine_six_spoke_neighbors_bare_of_twelve_highs c.many.fourFree c.many.no14
      c.ten c.many.lowGrade c.twelve (mem_inter.mp hvS).2 hv9 hv6 hw
  have hDegree (v : Fin 67) (_ : v ∈ A \ H) : G.degree v ≤ 13 := by
    simpa using c.many.no14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.many.fourFree v)
  have hLocal := ordinary_local_of_maximum_independent hA (hA10.trans c.ten.symm)
  have hPrivate := ordinary_private_budget_of_local c.many.fourFree hLocal
    ((filter_subset _ _).trans (show S ⊆ A from inter_subset_left)) hPure
  have hLowCard := card_sdiff_add_card_inter A H
  change (A \ H).card + S.card = A.card at hLowCard
  have hRetain : spokes G H p ≤ ((A \ H).filter (G.Adj p)).card := by
    have hAll (v : Fin 67) (hv : v ∈ A \ H) : G.Adj p v :=
      (mem_filter.mp (mem_sdiff.mp hv).1).2.1
    rw [filter_eq_self.mpr hAll]
    omega
  have hOrd := ordinary_low_contacts_lower_bound hA hLocal.1 hDegree hp hpA hRetain hPrivate
  change 2 * 67 + 15 * S.card + T.card + spokes G H p ≤
    (∑ v ∈ S, L v) + 17 * A.card + 2 * H.card at hOrd
  have hOrdLower : 14 * S.card + T.card ≤ (∑ v ∈ S, L v) + 50 := by
    have hH := c.twelve
    omega
  have hOrdUpper (n : Nat)
      (hException : ∀ v ∈ E, L v + 2 * K v ≤ 8 + n) :
      (∑ v ∈ S, L v) + 2 * (∑ v ∈ S, K v) ≤ 8 * S.card + 2 * T.card + n * E.card := by
    have hEach (v : Fin 67) (hv : v ∈ S) : L v + 2 * K v ≤ 8 +
        (if bareDegree G v = 9 ∧ spokes G H v = 6 then 2 else 0) +
        if spokes G H v ≠ 6 then n else 0 := by
      obtain ⟨hK, hB⟩ := hSpokeGrade v hv
      rcases hType v hv with hv5 | hv6
      · have hNe : spokes G H v ≠ 6 := by omega
        have hCost := hException v (mem_filter.mpr ⟨hv, hNe⟩)
        simpa [hv5] using hCost
      · have hEq : K v = bareDegree G v - 7 := by omega
        have hCost := c.six_six_spoke_low_degree_bonus hSpokes (mem_inter.mp hv).2 hv6 ⟨by omega, hB⟩
        simpa [L, hv6, hEq] using hCost
    have hSum := sum_le_sum (s := S) hEach
    simp only [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, smul_eq_mul] at hSum
    simpa [T, E, Nat.mul_comm] using hSum
  have hOrdUp := hOrdUpper 4 (by
    intro v hv
    obtain ⟨hvS, hvNe⟩ := mem_filter.mp hv
    have hv5 : spokes G H v = 5 := (hType v hvS).resolve_right hvNe
    obtain ⟨hK, hB⟩ := hSpokeGrade v hvS
    have hEq : K v = bareDegree G v - 6 := by omega
    have hCost := (c.six_five_spoke_low_degree_bonus hSpokes hv5 ⟨by omega, hB⟩).1
    simpa [L, hEq] using hCost)
  have hEachCross (v : Fin 67) (_ : v ∈ Y) :
      bareContacts G S v + (2 - bareContacts G S v) = 2 + (bareContacts G S v - 2) := by omega
  have hSumCross := sum_congr rfl hEachCross
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    ← sum_bareContacts_comm S Y] at hSumCross
  change (∑ v ∈ S, K v) + markedShortage G H A p =
    Y.card * 2 + ∑ v ∈ Y, (bareContacts G S v - 2) at hSumCross
  have hBase : 2 * spokes G H p + 1 + E.card ≤ ∑ v ∈ S, K v := by omega
  have hExtra (z : Fin 67) (hz : z ∈ Y) :
      2 * spokes G H p + 1 + E.card + (bareContacts G S z - 2) ≤ ∑ v ∈ S, K v := by
    have hTerm := single_le_sum (s := Y) (f := fun v => bareContacts G S v - 2)
      (fun _ _ => Nat.zero_le _) hz
    omega
  refine ⟨hS6, hE1, hOrdLower, hOrdUp, hBase, hExtra, ?_⟩
  rintro ⟨hSExact, hTExact, hEExact⟩
  change S.card = 6 at hSExact
  change T.card = 2 at hTExact
  change E.card = 1 at hEExact
  obtain ⟨e, he⟩ := card_pos.mp (show 0 < E.card by omega)
  have hUnique (v : Fin 67) (hv : v ∈ E) : v = e :=
    card_le_one.mp hE1 v hv e he
  by_cases he9 : bareDegree G e = 9
  · have hStrict := hOrdUpper 3 (by
      intro v hv
      have h9 : bareDegree G v = 9 := (hUnique v hv).symm ▸ he9
      obtain ⟨hvS, hvNe⟩ := mem_filter.mp hv
      have hv5 : spokes G H v = 5 := (hType v hvS).resolve_right hvNe
      obtain ⟨hK, hB⟩ := hSpokeGrade v hvS
      have hL5 := (c.six_five_spoke_low_degree_bonus hSpokes hv5 ⟨by omega, hB⟩).2 h9
      change L v = 5 at hL5
      omega)
    omega
  · have hEach (v : Fin 67) (hv : v ∈ S) : K v ≤ 1 +
        (if bareDegree G v = 9 ∧ spokes G H v = 6 then 1 else 0) +
        if spokes G H v ≠ 6 then 1 else 0 := by
      obtain ⟨hK, hB⟩ := hSpokeGrade v hv
      rcases hType v hv with hv5 | hv6
      · have hNe : spokes G H v ≠ 6 := by omega
        have hvNot9 : bareDegree G v ≠ 9 := fun h => he9 (hUnique v (mem_filter.mpr ⟨hv, hNe⟩) ▸ h)
        simp [hv5]
        omega
      · simp only [hv6, and_true, ne_eq, not_true_eq_false, if_false, add_zero]
        split <;> omega
    have hSK := sum_le_sum (s := S) hEach
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hSK
    change (∑ v ∈ S, K v) ≤ S.card + T.card + E.card at hSK
    omega

open Classical in
theorem Context.six_grade_le_nine (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {p : Fin 67} (hp : p ∈ H) :
    bareDegree G p ≤ 9 := by
  by_contra! hLarge
  have hMax := (bare_degree_le_independence_number G p).trans c.ten.le
  have hp10 : bareDegree G p = 10 := by omega
  let A := bareRow G p
  let S := A ∩ H
  let Y := (H \ A).erase p
  let T := S.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 6)
  let E := S.filter (fun v => spokes G H v ≠ 6)
  let K := ∑ v ∈ S, bareContacts G Y v
  let L := ∑ v ∈ S, ordinaryContacts G (lows H) v
  let P := H.filter (fun v => bareDegree G v = 10)
  let C₆ := fun v => (bareRow G v ∩ H).filter (fun w => spokes G H w = 6)
  have hpP : p ∈ P := mem_filter.mpr ⟨hp, hp10⟩
  have hPpos : 0 < P.card := card_pos.mpr ⟨p, hpP⟩
  have hPcap := c.six_grade_ten_count_le_two hSpokes
  change P.card ≤ 2 at hPcap
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  change S.card + spokes G H p = bareDegree G p at hCut
  obtain ⟨hS6, hE1, hOrdLow, hOrdUp, hKLow, hKExtra, hNoEqual⟩ :=
    c.six_grade_ten_row_tallies hSpokes hp hp10
  change 6 ≤ S.card at hS6
  change E.card ≤ 1 at hE1
  change 14 * S.card + T.card ≤ L + 50 at hOrdLow
  change L + 2 * K ≤ 8 * S.card + 2 * T.card + 4 * E.card at hOrdUp
  change 2 * spokes G H p + 1 + E.card ≤ K at hKLow
  change (∀ z ∈ Y, 2 * spokes G H p + 1 + E.card + (bareContacts G S z - 2) ≤ K) at hKExtra
  change ¬ (S.card = 6 ∧ T.card = 2 ∧ E.card = 1) at hNoEqual
  have hTNeighbors (v : Fin 67) (hv : v ∈ T) : P.card = 2 ∧ P ⊆ bareRow G v ∩ H := by
    obtain ⟨hvS, hv9, hv6⟩ := mem_filter.mp hv
    obtain ⟨hvA, hvH⟩ := mem_inter.mp hvS
    have hvp := six_complete_reverse_bare (mem_filter.mp hvA).2
    exact c.six_spoke_grade_nine_mate_uses_both_grade_tens hSpokes hp hp10 hvH hv6 hv9 hvp
  by_cases hP1 : P.card = 1
  · have hT0 : T.card = 0 := by
      by_contra hPos
      obtain ⟨v, hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
      have hTwo := (hTNeighbors v hv).1
      omega
    omega
  · have hP2 : P.card = 2 := by omega
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (P.erase p).card by
      have hCard := card_erase_of_mem hpP
      omega)
    obtain ⟨hqp, hqP⟩ := mem_erase.mp hq
    obtain ⟨hqH, hq10⟩ := mem_filter.mp hqP
    have hInd := c.six_grade_ten_highs_independent hSpokes
    have hqY : q ∈ Y := mem_erase.mpr ⟨hqp, mem_sdiff.mpr ⟨hqH, fun h =>
      hInd hpP hqP hqp.symm (mem_filter.mp h).2.1⟩⟩
    let R := C₆ p ∩ C₆ q
    have hTSub : T ⊆ R := by
      intro v hv
      obtain ⟨hvS, _, hv6⟩ := mem_filter.mp hv
      have hqV := (hTNeighbors v hv).2 hqP
      have hqv := six_complete_reverse_bare (mem_filter.mp (mem_inter.mp hqV).1).2
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hvS, hv6⟩,
        mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hqv⟩, (mem_inter.mp hvS).2⟩, hv6⟩⟩
    have hTLe := card_le_card hTSub
    have hRSub : R ⊆ S.filter (Bare G q) := by
      intro v hv
      obtain ⟨hvP, hvQ⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨(mem_filter.mp hvP).1,
        (mem_filter.mp (mem_inter.mp (mem_filter.mp hvQ).1).1).2⟩
    have hContacts : R.card ≤ bareContacts G S q := card_le_card hRSub
    have hPaid := hKExtra q hqY
    have hKStrong : 2 * spokes G H p + 1 + E.card + (R.card - 2) ≤ K := by omega
    have hTwoOfNoException (hE0 : E.card = 0) : 2 ≤ R.card := by
      by_contra! hFew
      let N := H \ P
      have hPH : P ⊆ H := filter_subset _ _
      have hN10 : N.card = 10 := by
        change (H \ P).card = 10
        rw [card_sdiff_of_subset hPH, c.twelve, hP2]
      have hRowN {u : Fin 67} (hu : u ∈ P) : bareRow G u ∩ H ⊆ N := by
        intro w hw
        obtain ⟨hwA, hwH⟩ := mem_inter.mp hw
        have huw : Bare G u w := (mem_filter.mp hwA).2
        exact mem_sdiff.mpr ⟨hwH, fun h => hInd hu h huw.1.ne huw.1⟩
      have hU : C₆ p ∪ C₆ q ⊆ N :=
        union_subset ((filter_subset _ _).trans (hRowN hpP))
          ((filter_subset _ _).trans (hRowN hqP))
      have hpEq : C₆ p = S := by
        apply Subset.antisymm (filter_subset _ _)
        intro v hv
        refine mem_filter.mpr ⟨hv, ?_⟩
        by_contra hNe
        have hPos : 0 < E.card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hNe⟩⟩
        omega
      have hqN5 := c.six_grade_ten_five_six_spoke_neighbors hSpokes hqH hq10
      change 5 ≤ (C₆ q).card at hqN5
      have hUnion := card_union_add_card_inter (C₆ p) (C₆ q)
      change (C₆ p ∪ C₆ q).card + R.card = (C₆ p).card + (C₆ q).card at hUnion
      have hCard := card_le_card hU
      have hCover := eq_of_subset_of_card_le hU (by
        have hPWidth : 6 ≤ (C₆ p).card := by rwa [hpEq]
        omega)
      have hqEq : C₆ q = bareRow G q ∩ H := by
        apply Subset.antisymm (filter_subset _ _)
        intro v hv
        have hvUn : v ∈ C₆ p ∪ C₆ q := hCover.symm ▸ hRowN hqP hv
        refine mem_filter.mpr ⟨hv, ?_⟩
        rcases mem_union.mp hvUn with hvP | hvQ
        · exact (mem_filter.mp hvP).2
        · exact (mem_filter.mp hvQ).2
      have hq4 := c.six_grade_ten_spokes_le_four hSpokes hqH hq10
      have hqCut := (bare_row_cut (G := G) (H := H) q).1
      rw [← hqEq] at hqCut
      rw [hpEq] at hUnion
      omega
    by_cases hE0 : E.card = 0
    · have hR2 := hTwoOfNoException hE0
      omega
    · have hE : E.card = 1 := by omega
      have hExact : S.card = 6 ∧ T.card = 2 ∧ E.card = 1 := by omega
      exact hNoEqual hExact

#print axioms Context.six_grade_ten_row_tallies
#print axioms Context.six_grade_le_nine

end
end Erdos151.Order67.TwelveHighTen
