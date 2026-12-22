import Order67TwelveHighTwelveSmallEightNineSeven
import Order67TwelveHighTwelveExclusiveSupply

/-! Exclusive low neighbors rule out the saturated four-isolate profile at independence twelve. -/
namespace Erdos151.Order67.TwelveHighUpper

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes bare_grade_spoke_split)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem reverse_bare {v w : Fin 67} (h : Bare G v w) : Bare G w v :=
  ⟨h.1.symm, fun ⟨x, hxw, hxv⟩ => h.2 ⟨x, hxv, hxw⟩⟩

open Classical in
private theorem Context.twelve_small_saturated_crossings (c : Context G H)
    (hIso : EightSpokesIsolated G H) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H) (huI : u ∉ I)
    (hb : bareDegree G u = 9) (hs : spokes G H u = 7)
    (hA4 : (eightSpokeHighs G H).card = 4) (hS8 : (I ∩ H).card = 8)
    (hAI : eightSpokeHighs G H ⊆ I) (hU : H.filter (Bare G u) ⊆ I)
    (hR : bareContacts G (I \ H) u = 4)
    (hGrades : ∀ v ∈ (I ∩ H) \ eightSpokeHighs G H, bareDegree G v = 9 ∧ spokes G H v = 7)
    (hE : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 4) :
    (∀ w ∈ H \ I, bareContacts G (I ∩ H) w = 2) ∧
      ∀ w ∉ I, w ≠ u → bareContacts G I w ≤ 2 := by
  let A := eightSpokeHighs G H
  let S := I ∩ H
  let D := S \ A
  let W := H \ I
  have hAS : A ⊆ S := fun v hv => mem_inter.mpr ⟨hAI hv, eight_spoke_highs_subset hv⟩
  have hD4 : D.card = 4 := by
    change (S \ A).card = 4
    rw [card_sdiff_of_subset hAS, show S.card = 8 from hS8, show A.card = 4 from hA4]
  have hW4 : W.card = 4 := by
    have hPart := card_sdiff_add_card_inter H I
    rw [inter_comm H I, hS8, c.twelve] at hPart
    exact Nat.add_right_cancel (hPart.trans (show 12 = 4 + 8 from rfl))
  have hUS : S.filter (Bare G u) = H.filter (Bare G u) := by
    apply Subset.antisymm (filter_subset_filter _ inter_subset_right)
    intro v hv
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hU hv, (mem_filter.mp hv).1⟩, (mem_filter.mp hv).2⟩
  have hHighU : bareContacts G S u = 2 := by
    have hSplit := bare_grade_spoke_split (G := G) (H := H) u
    have hContact : bareContacts G S u = bareContacts G H u := congrArg card hUS
    omega
  have hFull : bareContacts G I u = 6 := by
    have hPart := bareContacts_partition (G := G) (I := I) (H := H) u
    change bareContacts G (I \ H) u + bareContacts G S u = bareContacts G I u at hPart
    omega
  have hNoOther (w : Fin 67) (hw : w ∉ I) (hNe : w ≠ u) : bareContacts G I w ≤ 2 := by
    have hBoth := add_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
      (mem_sdiff.mpr ⟨mem_univ w, hw⟩) hNe.symm
    omega
  have hAZero (v : Fin 67) (hv : v ∈ A) : bareContacts G W v = 0 := by
    change (W.filter (Bare G v)).card = 0
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun w hw =>
      hIso v hv w (mem_sdiff.mp (mem_filter.mp hw).1).1 (mem_filter.mp hw).2.1
  have hDTwo (v : Fin 67) (hv : v ∈ D) : bareContacts G W v = 2 := by
    have hvI := (mem_inter.mp (mem_sdiff.mp hv).1).1
    have hSame : H.filter (Bare G v) = W.filter (Bare G v) := by
      ext w
      simp only [W, mem_filter, mem_sdiff]
      exact ⟨fun ⟨hwH, hw⟩ => ⟨⟨hwH, fun hwI => hI hvI hwI hw.1.ne hw.1⟩, hw⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    have hCount : bareContacts G H v = bareContacts G W v := congrArg card hSame
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    obtain ⟨hv9, hv7⟩ := hGrades v hv
    omega
  have hCross : (∑ w ∈ W, bareContacts G S w) = 8 := by
    rw [← sum_bareContacts_comm, ← sum_sdiff (f := fun v => bareContacts G W v) hAS]
    change (∑ v ∈ D, bareContacts G W v) + (∑ v ∈ A, bareContacts G W v) = 8
    rw [sum_eq_zero hAZero, add_zero]
    calc
      _ = ∑ _v ∈ D, (2 : Nat) := sum_congr rfl hDTwo
      _ = _ := by simp [hD4]
  have hLimit (w : Fin 67) (hw : w ∈ W) : bareContacts G S w ≤ 2 := by
    by_cases hwEq : w = u
    · simpa [hwEq] using hHighU.le
    · have hMono : bareContacts G S w ≤ bareContacts G I w :=
        card_le_card (filter_subset_filter _ inter_subset_left)
      exact hMono.trans (hNoOther w (mem_sdiff.mp hw).2 hwEq)
  have hCrossEq : (∑ w ∈ W, bareContacts G S w) = ∑ _w ∈ W, (2 : Nat) := by
    simp [hCross, hW4]
  exact ⟨(sum_eq_sum_iff_of_le hLimit).mp hCrossEq, hNoOther⟩

open Classical in
theorem Context.twelve_small_seven_spoke_grade_le_eight (c : Context G H)
    (hIso : EightSpokesIsolated G H) (hAlpha : G.indepNum = 12)
    (ha : 1 ≤ (eightSpokeHighs G H).card) (hFive : (eightSpokeHighs G H).card ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hs : spokes G H u = 7) : bareDegree G u ≤ 8 := by
  by_contra! hMore
  have hb : bareDegree G u = 9 := by
    have hTop := c.twelve_grade_le_eleven_of_isolate hIso hAlpha ha hu
    by_cases h11 : bareDegree G u = 11
    · have := (c.twelve_grade_eleven_shape_of_isolate hIso hAlpha ha hu h11).2
      omega
    · by_cases h10 : bareDegree G u = 10
      · have hCap := c.twelve_grade_ten_spokes_bound_of_small_eights hIso hAlpha ha hFive hu h10
        split at hCap <;> omega
      · omega
  obtain ⟨hA4, I, hI, hI12, huI, hS8, hAI, hU, hR, hGrades, hE⟩ :=
    c.twelve_small_nine_seven_terminal hIso hAlpha ha hFive hu hb hs
  let A := eightSpokeHighs G H
  let S := I ∩ H
  let D := S \ A
  let W := H \ I
  obtain ⟨hCross, _⟩ := c.twelve_small_saturated_crossings hIso hI hu huI hb hs hA4 hS8 hAI hU hR hGrades hE
  have hAS : A ⊆ S := fun v hv => mem_inter.mpr ⟨hAI hv, eight_spoke_highs_subset hv⟩
  have hD4 : D.card = 4 := by
    change (S \ A).card = 4
    rw [card_sdiff_of_subset hAS, show S.card = 8 from hS8, show A.card = 4 from hA4]
  have hW4 : W.card = 4 := by
    have hPart := card_sdiff_add_card_inter H I
    rw [inter_comm H I, hS8, c.twelve] at hPart
    exact Nat.add_right_cancel (hPart.trans (show 12 = 4 + 8 from rfl))
  have hAll (v : Fin 67) (hv : v ∈ H \ A) : bareDegree G v = 9 ∧ spokes G H v = 7 := by
    obtain ⟨hvH, hvA⟩ := mem_sdiff.mp hv
    by_cases hvI : v ∈ I
    · exact hGrades v (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvI, hvH⟩, hvA⟩)
    · have hvC := hCross v (mem_sdiff.mpr ⟨hvH, hvI⟩)
      change (S.filter (Bare G v)).card = 2 at hvC
      obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (S.filter (Bare G v)).card by omega)
      obtain ⟨hwS, hvw⟩ := mem_filter.mp hw
      have hwA : w ∉ A := fun h => hIso w h v hvH hvw.1.symm
      obtain ⟨hw9, hw7⟩ := hGrades w (mem_sdiff.mpr ⟨hwS, hwA⟩)
      obtain ⟨_, J, _, _, _, _, _, hW, _, hGrade, _⟩ :=
        c.twelve_small_nine_seven_terminal hIso hAlpha ha hFive (mem_inter.mp hwS).2 hw9 hw7
      exact hGrade v (mem_sdiff.mpr ⟨mem_inter.mpr
        ⟨hW (mem_filter.mpr ⟨hvH, reverse_bare hvw⟩), hvH⟩, hvA⟩)
  let E (v : Fin 67) := (lows H).filter fun x => Bare G v x ∧
    ∀ w ∈ H, w ≠ v → ¬ Bare G w x
  have hE4 (v : Fin 67) (hv : v ∈ H \ A) : 4 ≤ (E v).card := by
    obtain ⟨hv9, hv7⟩ := hAll v hv
    obtain ⟨hA4', J, hJ, hJ12, hvJ, hS8', hAJ, hV, hKeep, hGrades', hE'⟩ :=
      c.twelve_small_nine_seven_terminal hIso hAlpha ha hFive (mem_sdiff.mp hv).1 hv9 hv7
    obtain ⟨hCrossJ, hNoOther⟩ := c.twelve_small_saturated_crossings hIso hJ (mem_sdiff.mp hv).1
      hvJ hv9 hv7 hA4' hS8' hAJ hV hKeep hGrades' hE'
    have hSub : (J \ H).filter (Bare G v) ⊆ E v := by
      intro x hx
      obtain ⟨hxJH, hvx⟩ := mem_filter.mp hx
      obtain ⟨hxJ, hxH⟩ := mem_sdiff.mp hxJH
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hxH⟩, hvx, ?_⟩
      intro w hw hNe hwx
      by_cases hwJ : w ∈ J
      · exact hJ hwJ hxJ hwx.1.ne hwx.1
      · have hHigh := hCrossJ w (mem_sdiff.mpr ⟨hw, hwJ⟩)
        have hBound := hNoOther w hwJ hNe
        have hPos : 0 < bareContacts G (J \ H) w := card_pos.mpr ⟨x, mem_filter.mpr ⟨hxJH, hwx⟩⟩
        have hPart := bareContacts_partition (G := G) (I := J) (H := H) w
        omega
    have hCount : bareContacts G (J \ H) v ≤ (E v).card := card_le_card hSub
    omega
  have hChoose (v : Fin 67) (hv : v ∈ H \ A) := exists_subset_card_eq (hE4 v hv)
  let F (v : Fin 67) : Finset (Fin 67) := if h : v ∈ H \ A then Classical.choose (hChoose v h) else ∅
  have hSub (v : Fin 67) (hv : v ∈ H \ A) : F v ⊆ E v := by
    simpa only [F, dif_pos hv] using (Classical.choose_spec (hChoose v hv)).1
  have hSize (v : Fin 67) (hv : v ∈ H \ A) : (F v).card = 4 := by
    simpa only [F, dif_pos hv] using (Classical.choose_spec (hChoose v hv)).2
  have hDA : D ⊆ H \ A := fun v hv => mem_sdiff.mpr
    ⟨(mem_inter.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
  have hWA : W ⊆ H \ A := fun v hv => mem_sdiff.mpr
    ⟨(mem_sdiff.mp hv).1, fun h => (mem_sdiff.mp hv).2 (hAI h)⟩
  have hFibers (v : Fin 67) (hv : v ∈ H \ A) (w : Fin 67) (hw : w ∈ H \ A) (hne : v ≠ w) :
      Disjoint (F v) (F w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_filter.mp (hSub v hv hx)).2.2 w (mem_sdiff.mp hw).1 hne.symm
      (mem_filter.mp (hSub w hw hx')).2.1
  have hDCount : (D.biUnion F).card = 16 := by
    rw [card_biUnion (fun v hv w hw h => hFibers v (hDA hv) w (hDA hw) h),
      sum_congr rfl (fun v hv => hSize v (hDA hv)), sum_const, smul_eq_mul, hD4]
  have hWCount : (W.biUnion F).card = 16 := by
    rw [card_biUnion (fun v hv w hw h => hFibers v (hWA hv) w (hWA hw) h),
      sum_congr rfl (fun v hv => hSize v (hWA hv)), sum_const, smul_eq_mul, hW4]
  have hGroups : Disjoint (D.biUnion F) (W.biUnion F) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hx
    obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx'
    have hne : v ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ (mem_inter.mp (mem_sdiff.mp hv).1).1)
    exact Finset.disjoint_left.mp (hFibers v (hDA hv) w (hWA hw) hne) hxv hxw
  have hLowGroup {V : Finset (Fin 67)} (hV : V ⊆ H \ A) : Disjoint (V.biUnion F) H := by
    apply Finset.disjoint_left.mpr
    intro x hx hxH
    obtain ⟨v, hv, hxV⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp (mem_filter.mp (hSub v (hV hv) hxV)).1).2 hxH
  have hX4 : (I \ H).card = 4 := by
    have hPart := card_sdiff_add_card_inter I H
    omega
  apply twelve_exclusive_low_supply_impossible c.many.fourFree c.many.no14 hI hI12 c.many.lowGrade
    hX4 hD4 (show D ⊆ I ∩ H from sdiff_subset) hDCount hWCount hGroups (hLowGroup hDA) (hLowGroup hWA)
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hx
    exact ⟨v, hv, (mem_filter.mp (hSub v (hDA hv) hxv)).2⟩
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hx
    exact ⟨v, hv, (mem_filter.mp (hSub v (hWA hv) hxv)).2⟩

#print axioms Context.twelve_small_seven_spoke_grade_le_eight

end Erdos151.Order67.TwelveHighUpper
