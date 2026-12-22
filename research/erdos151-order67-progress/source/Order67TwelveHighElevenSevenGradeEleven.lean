import Order67TwelveHighElevenSevenEntry
import Order67ElevenHighTenSevenNeighbor
import Order67TwelveHighUpperIsolation

/-! Exclude bare degree eleven after the seven-spoke grade restrictions. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes effective bare_grade_spoke_split
  low_bare_contacts_after_enlargement step_high_bound center_omitted_of_positive_low_bare_contacts retained_center_contact
  ordinary_private_fiber_weight_bound)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.seven_raw_sum_add_loss (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) (I : Finset (Fin 67))
    (penalty : Fin 67 → Nat)
    (hEach : ∀ v ∈ I ∩ H, bareDegree G v + penalty v ≤ 8 + (7 - spokes G H v)) :
    (∑ v ∈ I, bareDegree G v) + (∑ v ∈ I ∩ H, penalty v) ≤
      5 * I.card + 3 * (I ∩ H).card + sevenSpokeLoss G H I := by
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at hSum
  change (∑ v ∈ I ∩ H, bareDegree G v) + (∑ v ∈ I ∩ H, penalty v) ≤
    (I ∩ H).card * 8 + sevenSpokeLoss G H I at hSum
  have hPart := (c.seven_upper hSpokes).many.raw_partition_bound I
  have hCount := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.seven_grade_add_spokes (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v ≤ 8 + (7 - spokes G H v) := by
  have hCap := (bare_degree_le_independence_number G v).trans_eq c.eleven
  by_cases hb11 : bareDegree G v = 11
  · have := hEleven v hv hb11
    omega
  by_cases hb10 : bareDegree G v = 10
  · have := hTen v hv hb10
    omega
  by_cases hs7 : spokes G H v = 7
  · have := hSeven v hv hs7
    omega
  have := hSpokes v hv
  omega

open Classical in
private theorem bare_symm_seven_eleven {v w : Fin 67} (h : Bare G v w) : Bare G w v :=
  ⟨h.1.symm, fun ⟨x, hxw, hxv⟩ => h.2 ⟨x, hxv, hxw⟩⟩

open Classical in
private theorem Context.seven_eleven_profile (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    {p : Fin 67} (hp : p ∈ H) (hp11 : bareDegree G p = 11) :
    spokes G H p ≤ 2 ∧ (∀ w ∈ H, w ≠ p → bareDegree G w ≤ 9) ∧
      ∃ v ∈ H, Bare G v p ∧ spokes G H v = 7 ∧ bareDegree G v = 8 := by
  let I := bareRow G p
  let S := I ∩ H
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ p
  have hI11 : I.card = 11 := hp11
  have hpI : p ∉ I := fun h => G.irrefl (mem_filter.mp h).2.1
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hMark := (c.seven_upper hSpokes).no_eight_marked_budget hSpokes hI (mem_sdiff.mpr ⟨hp, hpI⟩)
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (I \ H) p at hKeep
  have hCenter := centered_excess hI hpI
  have hBare : bareContacts G I p = 11 := by
    change (I.filter (Bare G p)).card = 11
    rw [filter_eq_self.mpr (fun _ (hx : _ ∈ I) => (mem_filter.mp hx).2), hI11]
  have hSCard := (bare_row_cut (G := G) (H := H) p).1
  rw [hp11] at hSCard
  change S.card + spokes G H p = 11 at hSCard
  have hBudget : sevenSpokeLoss G H I + spokes G H p ≤ 5 := by omega
  have hGrade (w : Fin 67) (hw : w ∈ H) : bareDegree G w ≤ 8 + (7 - spokes G H w) :=
    c.seven_grade_add_spokes hSpokes hSeven hTen hEleven hw
  have hRaw := c.seven_raw_sum_add_loss hSpokes I (fun _ => 0)
    (fun w hw => by simpa using hGrade w (mem_inter.mp hw).2)
  change _ ≤ 5 * I.card + 3 * S.card + sevenSpokeLoss G H I at hRaw
  have hp2 : spokes G H p ≤ 2 := by omega
  let T := S.filter (fun w => spokes G H w = 7)
  have hT6 : 6 ≤ T.card := by
    have hSum := sum_le_sum (s := S) (f := fun w => if spokes G H w ≠ 7 then 1 else 0)
      (g := fun w => 7 - spokes G H w) (fun w hw => by
        have := hSpokes w (mem_inter.mp hw).2
        split <;> omega)
    rw [← sum_filter] at hSum
    have hCount := card_filter_add_card_filter_not (s := S) (fun w => spokes G H w = 7)
    change T.card + (S.filter (fun w => spokes G H w ≠ 7)).card = S.card at hCount
    simp only [sum_const, smul_eq_mul, mul_one] at hSum
    change (S.filter (fun w => spokes G H w ≠ 7)).card ≤ sevenSpokeLoss G H I at hSum
    omega
  have hTG (w : Fin 67) (hw : w ∈ T) : bareDegree G w = 8 ∧ bareContacts G H w = 1 := by
    obtain ⟨hwS, hw7⟩ := mem_filter.mp hw
    have hwH := (mem_inter.mp hwS).2
    have hwP : Bare G w p := bare_symm_seven_eleven (mem_filter.mp (mem_inter.mp hwS).1).2
    have hCount : 0 < bareContacts G H w := card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, hwP⟩⟩
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    have hGrade := hSeven w hwH hw7
    omega
  have hOther (w : Fin 67) (hw : w ∈ H) (hwP : w ≠ p) : bareDegree G w ≤ 9 := by
    have hLimit := (bare_degree_le_independence_number G w).trans_eq c.eleven
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    have hBareCap : bareContacts G H w ≤ 4 := by
      by_cases hwS : w ∈ S
      · have hSub : H.filter (Bare G w) ⊆ H \ S := by
          intro y hy
          obtain ⟨hyH, hEdge⟩ := mem_filter.mp hy
          exact mem_sdiff.mpr ⟨hyH, fun hyS =>
            hI (mem_inter.mp hwS).1 (mem_inter.mp hyS).1 hEdge.1.ne hEdge.1⟩
        have hPart := card_sdiff_add_card_eq_card (show S ⊆ H from inter_subset_right)
        rw [c.twelve] at hPart
        have hN := card_le_card hSub
        change bareContacts G H w ≤ (H \ S).card at hN
        omega
      · have hSub : H.filter (Bare G w) ⊆ H \ insert p T := by
          intro y hy
          obtain ⟨hyH, hEdge⟩ := mem_filter.mp hy
          refine mem_sdiff.mpr ⟨hyH, ?_⟩
          intro hyPT
          rcases mem_insert.mp hyPT with rfl | hyT
          · exact hwS (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, bare_symm_seven_eleven hEdge⟩, hw⟩)
          · have hBoth : ({p,w} : Finset (Fin 67)) ⊆ H.filter (Bare G y) := by
              apply insert_subset
              · exact mem_filter.mpr ⟨hp, bare_symm_seven_eleven (mem_filter.mp (mem_inter.mp (mem_filter.mp hyT).1).1).2⟩
              · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hw, bare_symm_seven_eleven hEdge⟩)
            have hCap := card_le_card hBoth
            rw [card_insert_of_notMem (by simpa [eq_comm] using hwP), card_singleton] at hCap
            change 2 ≤ bareContacts G H y at hCap
            have := (hTG y hyT).2
            omega
        have hpT : p ∉ T := fun h => hpI (mem_inter.mp (mem_filter.mp h).1).1
        have hPart := card_sdiff_add_card_eq_card
          (insert_subset hp ((filter_subset _ _).trans (show S ⊆ H from inter_subset_right)) : insert p T ⊆ H)
        rw [card_insert_of_notMem hpT, c.twelve] at hPart
        have hN := card_le_card hSub
        change bareContacts G H w ≤ (H \ insert p T).card at hN
        have hwNoLoop : w ∉ H.filter (Bare G w) := fun h => G.irrefl (mem_filter.mp h).2.1
        have hwOut : w ∈ H \ insert p T := by
          exact mem_sdiff.mpr ⟨hw, fun h => (mem_insert.mp h).elim hwP (fun ht => hwS (mem_filter.mp ht).1)⟩
        have hErase : H.filter (Bare G w) ⊆ (H \ insert p T).erase w :=
          fun y hy => mem_erase.mpr ⟨fun h => hwNoLoop (h ▸ hy), hSub hy⟩
        have hLast := card_le_card hErase
        rw [card_erase_of_mem hwOut] at hLast
        change bareContacts G H w ≤ (H \ insert p T).card - 1 at hLast
        omega
    by_cases hb10 : bareDegree G w = 10
    · have := hTen w hw hb10
      omega
    by_cases hb11 : bareDegree G w = 11
    · have := hEleven w hw hb11
      omega
    omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨hvS, hv7⟩ := mem_filter.mp hv
  exact ⟨hp2, hOther, v, (mem_inter.mp hvS).2,
    bare_symm_seven_eleven (mem_filter.mp (mem_inter.mp hvS).1).2, hv7, (hTG v hv).1⟩

open Classical in
theorem Context.grade_eleven_pure (c : Context G H) {p : Fin 67}
    (hp11 : bareDegree G p = 11) : ∀ x, G.Adj p x → Bare G p x := by
  intro x hx
  by_contra hNot
  let I := bareRow G p
  have hI : G.IsIndepSet I := bareNeighbors_independent G univ p
  have hI11 : I.card = 11 := hp11
  have hxOut : x ∉ I := fun h => hNot (mem_filter.mp h).2
  have hMiss (y : Fin 67) (hy : y ∈ I) : ¬ G.Adj x y := fun hxy =>
    (mem_filter.mp hy).2.2 ⟨x, hx.symm, hxy⟩
  have hCard := (indep_insert_of_misses hI hMiss).card_le_indepNum
  rw [card_insert_of_notMem hxOut, hI11, c.eleven] at hCard
  omega

open Classical in
private theorem Context.seven_eleven_case_raw_nine_other (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7) {p : Fin 67}
    (hOther : ∀ w ∈ H, w ≠ p → bareDegree G w ≤ 9) (I : Finset (Fin 67)) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card + 4 * (I ∩ H).card + 2 := by
  have hGrade (w : Fin 67) (hw : w ∈ I ∩ H) :
      bareDegree G w ≤ 9 + (if w = p then 2 else 0) := by
    by_cases hwP : w = p
    · have := (bare_degree_le_independence_number G w).trans_eq c.eleven
      simp only [if_pos hwP]
      omega
    · simpa [hwP] using hOther w (mem_inter.mp hw).2 hwP
  have hSum := sum_le_sum hGrade
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hSum
  have hTwo : (∑ w ∈ I ∩ H, if w = p then (2 : Nat) else 0) ≤ 2 := by
    by_cases hp : p ∈ I ∩ H <;> simp [hp]
  have hRaw := (c.seven_upper hSpokes).many.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
private theorem Context.seven_eleven_case_ten_local (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 8 + (7 - spokes G H w))
    {v : Fin 67} (hv : v ∈ H) {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hKeep : 5 ≤ bareContacts G (I \ H) v) : OrdinaryLocal G I := by
  by_contra hNot
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
  have hJ11 : J.card = 11 := by have := hStep.size; omega
  have hLocal := ordinary_local_of_maximum_independent hJ (hJ11.trans c.eleven.symm)
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hWidthJ := step_high_bound (H := H) hStep
  have hKeepJ := low_bare_contacts_after_enlargement (H := H) v hStep
  have hvJ := center_omitted_of_positive_low_bare_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hMark := (c.seven_upper hSpokes).no_eight_marked_budget hSpokes hJ (mem_sdiff.mpr ⟨hv, hvJ⟩)
  have hTotal : bareContacts G (J \ H) v ≤ bareContacts G J v :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hCenter := centered_excess hJ hvJ
  have hRaw := c.seven_raw_sum_add_loss hSpokes J (fun _ => 0)
    (fun w hw => by simpa using hGrade w (mem_inter.mp hw).2)
  simp only [sum_const_zero, add_zero] at hRaw
  omega

open Classical in
private theorem Context.seven_eleven_case_no_ten (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 8 + (7 - spokes G H w))
    {p v : Fin 67} (hp : p ∈ H) (hv : v ∈ H) (hp11 : bareDegree G p = 11)
    (hp2 : spokes G H p ≤ 2) (hOther : ∀ w ∈ H, w ≠ p → bareDegree G w ≤ 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hKeep : 5 ≤ bareContacts G (I \ H) v) (hTotal : 6 ≤ bareContacts G I v) : False := by
  have hLocal := c.seven_eleven_case_ten_local hSpokes hGrade hv hI hI10 hWidth hKeep
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hvI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hMark := (c.seven_upper hSpokes).no_eight_marked_budget hSpokes hI (mem_sdiff.mpr ⟨hv, hvI⟩)
  have hCenter := centered_excess hI hvI
  have hRough := c.seven_eleven_case_raw_nine_other hSpokes hOther I
  have hWidth4 : (I ∩ H).card = 4 := by omega
  by_cases hpI : p ∈ I
  · have hPenalty (w : Fin 67) (hw : w ∈ I ∩ H) :
        bareDegree G w + (if w = p then 2 else 0) ≤ 8 + (7 - spokes G H w) := by
      split <;> rename_i hwP
      · subst w
        omega
      · simpa using hGrade w (mem_inter.mp hw).2
    have hRaw := c.seven_raw_sum_add_loss hSpokes I (fun w => if w = p then 2 else 0) hPenalty
    have hpS : p ∈ I ∩ H := mem_inter.mpr ⟨hpI, hp⟩
    simp only [sum_ite_eq', hpS, if_true] at hRaw
    omega
  · have hRaw := independent_bare_sum_high_low_cap (I := I) c.lowGrade (fun w hw =>
      hOther w (mem_inter.mp hw).2 (fun h => hpI (h ▸ (mem_inter.mp hw).1)))
    have hPart := card_sdiff_add_card_inter I H
    omega

open Classical in
private theorem Context.seven_eleven_case_no_nine (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hGrade : ∀ w ∈ H, bareDegree G w ≤ 8 + (7 - spokes G H w))
    {p v : Fin 67} (hp : p ∈ H) (hv : v ∈ H) (hp11 : bareDegree G p = 11)
    (hp2 : spokes G H p ≤ 2) (hOther : ∀ w ∈ H, w ≠ p → bareDegree G w ≤ 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 2)
    (hKeep : 6 ≤ bareContacts G (I \ H) v) (hTotal : 7 ≤ bareContacts G I v) : False := by
  by_cases hLocal : OrdinaryLocal G I
  · have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
    have hvI := center_omitted_of_positive_low_bare_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
    have hCenter := centered_excess hI hvI
    have hRaw := c.seven_eleven_case_raw_nine_other hSpokes hOther I
    omega
  · obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hLocal
    have hJ10 : J.card = 10 := by have := hStep.size; omega
    have hWidthJ := step_high_bound (H := H) hStep
    have hKeepJ := low_bare_contacts_after_enlargement (H := H) v hStep
    let T := I.filter (Bare G v)
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hTJ : T ∩ J ⊆ J.filter (Bare G v) := fun w hw =>
      mem_filter.mpr ⟨(mem_inter.mp hw).2, (mem_filter.mp (mem_inter.mp hw).1).2⟩
    have hRetain := enlargement_chain_retains_lows hChain (empty_subset I)
      (show T ⊆ I from filter_subset _ _) (by simp)
    have hBound := card_le_card hTJ
    simp only [empty_sdiff, card_empty, Nat.sub_zero] at hRetain
    change bareContacts G I v - 1 ≤ (T ∩ J).card at hRetain
    change (T ∩ J).card ≤ bareContacts G J v at hBound
    exact c.seven_eleven_case_no_ten hSpokes hGrade hp hv hp11 hp2 hOther hJ hJ10
      (by omega) (by omega) (by omega)

open Classical in
theorem Context.seven_bare_grade_le_ten (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSeven : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (hTen : ∀ v ∈ H, bareDegree G v = 10 → spokes G H v ≤ 5)
    (hEleven : ∀ v ∈ H, bareDegree G v = 11 → spokes G H v ≤ 3)
    {p : Fin 67} (hp : p ∈ H) : bareDegree G p ≤ 10 := by
  by_contra! hGradeP
  have hp11 : bareDegree G p = 11 := by
    have := (bare_degree_le_independence_number G p).trans_eq c.eleven
    omega
  obtain ⟨hp2, hOther, v, hv, hvp, hv7, _⟩ := c.seven_eleven_profile hSpokes hSeven hTen hEleven hp hp11
  have hGrade (w : Fin 67) (hw : w ∈ H) := c.seven_grade_add_spokes hSpokes hSeven hTen hEleven hw
  let L := (lows H).filter (Bare G v)
  let A := insert p L
  have hL7 : L.card = 7 := hv7
  have hLL : L ⊆ lows H := filter_subset _ _
  have hpL : p ∉ L := fun h => (mem_sdiff.mp (hLL h)).2 hp
  have hpA : p ∈ A := mem_insert_self _ _
  have hA8 : A.card = 8 := by
    change (insert p L).card = 8
    rw [card_insert_of_notMem hpL, hL7]
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G v x := by
    rcases mem_insert.mp hx with rfl | hx
    · exact hvp
    · exact (mem_filter.mp hx).2
  have hA : G.IsIndepSet A := (bareNeighbors_independent G univ v).mono
    (coe_subset.mpr fun x hx => mem_filter.mpr ⟨mem_univ _, hOld x hx⟩)
  have hvA : v ∉ A := fun h => G.irrefl (hOld v h).1
  have hHigh (x : Fin 67) (hx : x ∈ A) (hxH : x ∈ H) : x = p := by
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    · exact ((mem_sdiff.mp (hLL hx)).2 hxH).elim
  have hNoNine {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
      (hJ9 : J.card = 9) (hWidth : (J ∩ H).card ≤ 2) (hLost : (A \ J).card ≤ 1) : False := by
    have hChain : EnlargementChain A J 1 := .step (by omega) hLost (.refl J)
    have hTotal := (retained_center_contact hOld hJ hChain (by omega)).2
    change A.card - 1 ≤ bareContacts G J v at hTotal
    have hKeep := enlargement_chain_retains_lows hChain (empty_subset A) (subset_insert p L) (by simp)
    simp only [empty_sdiff, card_empty, Nat.sub_zero] at hKeep
    have hLow : L ∩ J ⊆ (J \ H).filter (Bare G v) := by
      intro x hx
      obtain ⟨hxL, hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ, (mem_sdiff.mp (hLL hxL)).2⟩, (mem_filter.mp hxL).2⟩
    have hKeepLow := card_le_card hLow
    change (L ∩ J).card ≤ bareContacts G (J \ H) v at hKeepLow
    exact c.seven_eleven_case_no_nine hSpokes hGrade hp hv hp11 hp2 hOther hJ hJ9 hWidth
      (by omega) (by omega)
  have hDom : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    obtain ⟨x, hx, hNo⟩ := hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hNo
    have hJ9 : J.card = 9 := by
      change (insert x A).card = 9
      rw [card_insert_of_notMem hx, hA8]
    have hSub : J ∩ H ⊆ {x, p} := by
      intro y hy
      obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with rfl | hyA
      · exact mem_insert_self _ _
      · rw [hHigh y hyA hyH]
        exact mem_insert_of_mem (mem_singleton_self p)
    have hLost : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    exact hNoNine hJ hJ9 ((card_le_card hSub).trans card_le_two) (by simp [hLost])
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hSmall : a = p ∨ x ∉ H) (hxy : x ≠ y) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hJSize⟩ := swap_two hA ha hx hy hxy hMiss
    have hJ9 : J.card = 9 := by
      change J.card = A.card + 1 at hJSize
      omega
    have hWidth : (J ∩ H).card ≤ 2 := by
      rcases hSmall with rfl | hxL
      · apply (card_le_card (t := {x, y}) ?_).trans card_le_two
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact mem_insert_self _ _
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact mem_insert_of_mem (mem_singleton_self _)
        · exact ((ne_of_mem_erase hzJ) (hHigh z (mem_of_mem_erase hzJ) hzH)).elim
      · apply (card_le_card (t := {y, p}) ?_).trans card_le_two
        intro z hz
        obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact (hxL hzH).elim
        rcases mem_insert.mp hzJ with rfl | hzJ
        · exact mem_insert_self _ _
        · rw [hHigh z (mem_of_mem_erase hzJ) hzH]
          exact mem_insert_of_mem (mem_singleton_self _)
    have hLost : A \ J ⊆ {a} := by
      intro z hz
      obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hNe
      exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hNe, hzA⟩)))
    exact hNoNine hJ hJ9 hWidth (by simpa using card_le_card hLost)
  have hMixed (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxL : x ∉ H) (hxy : x ≠ y) : G.Adj x y := hPair a ha x y hx hy (Or.inr hxL) hxy
  have hNoTriple (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67)) (hT3 : T.card = 3)
      (hPriv : ∀ x ∈ T, OrdinaryPrivateAt G A a x) : ¬ G.IsIndepSet T := by
    intro hT
    let I := A.erase a ∪ T
    have hI : G.IsIndepSet I := by
      intro x hx y hy hxy hEdge
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hA (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hEdge
      · exact (hPriv y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hEdge.symm
      · exact (hPriv x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hEdge
      · exact hT hx hy hxy hEdge
    have hDis : Disjoint (A.erase a) T :=
      disjoint_left.mpr fun x hx hxT => (hPriv x hxT).1 (mem_of_mem_erase hx)
    have hI10 : I.card = 10 := by
      change (A.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis, card_erase_of_mem ha, hA8, hT3]
    have hWidth : (I ∩ H).card ≤ 4 := by
      have hSub : I ∩ H ⊆ insert p T := by
        intro x hx
        obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
        rcases mem_union.mp hxI with hxOld | hxT
        · rw [hHigh x (mem_of_mem_erase hxOld) hxH]
          exact mem_insert_self _ _
        · exact mem_insert_of_mem hxT
      have h := card_le_card hSub
      have hInsert := card_insert_le p T
      omega
    have hKept : L.erase a ⊆ (I \ H).filter (Bare G v) := by
      intro x hx
      obtain ⟨hxNe, hxL⟩ := mem_erase.mp hx
      have hxI : x ∈ I := mem_union_left T (mem_erase.mpr ⟨hxNe, mem_insert_of_mem hxL⟩)
      exact mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (hLL hxL)).2⟩, (mem_filter.mp hxL).2⟩
    have hLow := card_le_card hKept
    change (L.erase a).card ≤ bareContacts G (I \ H) v at hLow
    have hErase := pred_card_le_card_erase (s := L) (a := a)
    have hTotal : bareContacts G (I \ H) v ≤ bareContacts G I v :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    exact c.seven_eleven_case_no_ten hSpokes hGrade hp hv hp11 hp2 hOther hI hI10 hWidth
      (by omega) (by omega)
  let O := univ \ A
  let F (a : Fin 67) := fiber G A O a
  let U (a : Fin 67) := fiber G A (O ∩ H) a
  have hpSmall : (F p).card ≤ 1 := by
    by_contra! hBig
    obtain ⟨x, hx, y, hy, hNe⟩ := one_lt_card.mp hBig
    have hxP := fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyP := fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2
    have hpure := c.grade_eleven_pure hp11
    have hBare := hpure x hxP.2.1.symm
    exact hBare.2 ⟨y, hyP.2.1, (hPair p hpA x y hxP hyP (Or.inl rfl) hNe).symm⟩
  have hWeight (a : Fin 67) (ha : a ∈ L) : 5 * (F a).card ≤ 10 + 3 * (U a).card := by
    let Lf := fiber G A (O \ H) a
    have hLf : Lf = (F a).filter (· ∉ H) := by
      ext x
      simp only [Lf, F, fiber, mem_filter, mem_sdiff]
      tauto
    have hUf : U a = (F a).filter (· ∈ H) := by
      ext x
      simp only [U, F, fiber, mem_filter, mem_inter]
      tauto
    have hPart := card_filter_add_card_filter_not (s := F a) (fun x => x ∈ H)
    rw [← hUf, ← hLf] at hPart
    have hOne := ordinary_private_fiber_weight_bound (H := H) c.fourFree hMixed hNoTriple
      (mem_insert_of_mem ha : a ∈ A)
    change 5 * (Lf.card + (U a).card) ≤ 10 + 3 * (U a).card at hOne
    omega
  have hSum := sum_le_sum (s := L) hWeight
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hL7] at hSum
  have hCenter : A.filter (G.Adj v) = A := filter_eq_self.mpr (fun x hx => (hOld x hx).1)
  have hHighCap : (oneContact G A (O ∩ H)).card ≤ 10 := by
    have hSub : oneContact G A (O ∩ H) ⊆ (H.erase p).erase v := by
      intro x hx
      obtain ⟨hxO, hxH⟩ := mem_inter.mp (mem_filter.mp hx).1
      have hxp : x ≠ p := fun h => (mem_sdiff.mp hxO).2 (h ▸ hpA)
      have hxv : x ≠ v := by
        intro h
        subst x
        have hOne : (A.filter (G.Adj v)).card = 1 := (mem_filter.mp hx).2
        rw [hCenter, hA8] at hOne
        omega
      exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxp, hxH⟩⟩
    have hBound := card_le_card hSub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hvp.1.ne, hv⟩), card_erase_of_mem hp, c.twelve] at hBound
    omega
  have hU := sum_fiber_sizes G A (O ∩ H)
  change (∑ a ∈ A, (U a).card) = (oneContact G A (O ∩ H)).card at hU
  have hUOther := sum_le_sum_of_subset_of_nonneg (f := fun a => (U a).card)
    (subset_insert p L) (fun _ _ _ => Nat.zero_le _)
  change (∑ a ∈ L, (U a).card) ≤ ∑ a ∈ A, (U a).card at hUOther
  have hF := sum_fiber_sizes G A O
  change (∑ a ∈ insert p L, (F a).card) = (oneContact G A O).card at hF
  rw [sum_insert hpL] at hF
  have hDegree := pure_vertex_degree_eq_bare_degree (c.grade_eleven_pure hp11)
  have hDCap := sum_le_sum (s := L) (fun w _ => (c.seven_upper hSpokes).degree_le_thirteen w)
  rw [sum_const, smul_eq_mul, hL7] at hDCap
  have hD : (∑ w ∈ A, G.degree w) = G.degree p + ∑ w ∈ L, G.degree w := sum_insert hpL
  have hExtra := single_le_sum (s := O) (f := fun x => (A.filter (G.Adj x)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ v, hvA⟩)
  rw [hCenter, hA8] at hExtra
  have hInc := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + (oneContact G A O).card =
    2 * (67 - A.card) + (∑ x ∈ O, ((A.filter (G.Adj x)).card - 2)) at hInc
  omega

#print axioms Context.seven_bare_grade_le_ten

end Erdos151.Order67.TwelveHighEleven
