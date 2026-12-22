import Order67ThirteenHighTenMAtMostTwoSelectedMate
import Order67ThirteenHighTenLunaSelectedCenter

/-! Transfer the selected-center purity argument to the live selected-mate
branch, whose global spoke cap is seven and whose grade-nine center has an
explicit low-grade bare mate. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_nine_five_low_mate_pure_of_seven_spoke_cap
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {y w : Fin 67} (hy : y ∈ H) (hy9 : bareDegree G y = 9)
    (hy5 : spokes G H y = 5) (hw : w ∈ H) (hyw : Bare G y w)
    (hwSmall : bareDegree G w ≤ 8) :
    ∀ v, G.Adj y v → Bare G y v := by
  let c : Erdos151.Order67.ManyHigh.Context G H :=
    { fourFree := hG
      no14 := hNo14
      highCount := by omega
      lowGrade := hLow
      spokesCap := by
        intro x hx
        exact (hSpokes x hx).trans (by omega) }
  intro v hyv
  by_contra hNotBare
  let A := bareRow G y
  let I := insert v A
  have hvA : v ∉ A := fun h => hNotBare (Finset.mem_filter.mp h).2
  have hA9 : A.card = 9 :=
    (Erdos151.Order67.TwelveHighUpper.bare_row_card y).trans hy9
  have hI10 : I.card = 10 := by rw [card_insert_of_notMem hvA, hA9]
  have hI : G.IsIndepSet I :=
    indep_insert_of_misses (Erdos151.Order67.TwelveHighUpper.bare_row_independent y)
      (fun x hx hvx => (Finset.mem_filter.mp hx).2.2 ⟨v, hyv.symm, hvx⟩)
  have hyI : y ∉ I := by
    intro h
    exact hI h (mem_insert_self _ _) hyv.ne hyv
  have hwI : w ∈ I := mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem_univ _, hyw⟩)
  have hAI : A ⊆ I := subset_insert _ _
  have hHi : (A ∩ H).card = 4 := by
    have h := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change (A ∩ H).card + spokes G H y = bareDegree G y at h
    omega
  have hAL : (A \ H).card = 5 := by
    have h := card_sdiff_add_card_inter A H
    rw [hA9, hHi] at h
    omega
  have hLowRet : 5 ≤ bareContacts G (I \ H) y := by
    have hsub : A \ H ⊆ (I \ H).filter (Bare G y) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAI (mem_sdiff.mp hx).1,
        (mem_sdiff.mp hx).2⟩, (mem_filter.mp (mem_sdiff.mp hx).1).2⟩
    change 5 ≤ ((I \ H).filter (Bare G y)).card
    have hCard := card_le_card hsub
    rw [hAL] at hCard
    exact hCard
  have hCont : 9 ≤ bareContacts G I y := by
    have hsub : A ⊆ I.filter (Bare G y) := by
      intro x hx
      exact mem_filter.mpr ⟨hAI hx, (Finset.mem_filter.mp hx).2⟩
    change 9 ≤ (I.filter (Bare G y)).card
    have hCard := card_le_card hsub
    rw [hA9] at hCard
    exact hCard
  have hLoc : OrdinaryLocal G I :=
    ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)
  have hf : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLoc hI10
  have hUpper : I ∩ H ⊆ insert v (A ∩ H) := by
    intro x hx
    obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxA, hxH⟩)
  have hWidth := (card_le_card hUpper).trans (card_insert_le v (A ∩ H))
  have hPart := c.raw_partition_bound I
  have hCardPart := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I)
    (f := fun x => bareContacts G I x - 2) (fun _ _ => Nat.zero_le _)
    (mem_sdiff.mpr ⟨mem_univ y, hyI⟩)
  have hHsum := sum_le_sum (s := I ∩ H) (g := fun _ => 9)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const, smul_eq_mul] at hHsum
  have hFive : (I ∩ H).card = 5 := by omega
  have hvH : v ∈ H := by
    by_contra hn
    have hs : I ∩ H ⊆ A ∩ H := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_insert.mp hxI).resolve_left (fun h => hn (h ▸ hxH)), hxH⟩
    have := card_le_card hs
    omega
  have hEach (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x = 9 := by
    have hR := sum_le_sum (s := (I ∩ H).erase x) (g := fun _ => 9)
      (fun z hz => hGrade z (mem_inter.mp (mem_of_mem_erase hz)).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hFive] at hR
    have hR' := sum_erase_add (I ∩ H) (bareDegree G) hx
    have hg := hGrade x (mem_inter.mp hx).2
    omega
  have hY : bareDegree G v = 9 := hEach v (mem_inter.mpr ⟨mem_insert_self _ _, hvH⟩)
  have hW : bareDegree G w = 9 := hEach w (mem_inter.mpr ⟨hwI, hw⟩)
  omega

#print axioms thirteen_ten_nine_five_low_mate_pure_of_seven_spoke_cap

open Classical in
theorem thirteen_ten_selected_mate_four_nine_low_mate_pure
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9)
    (hv6 : spokes G H v = 6) (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card = 2)
    {y : Fin 67} (hyK : y ∈ K ∩ H) (hy5 : spokes G H y = 5) :
    ∃ w ∈ K ∩ H, spokes G H w = 7 ∧ bareDegree G w = 8 ∧
      (∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9) ∧
      (∃ z ∈ (H.filter (fun x => spokes G H x = 7)) \ K,
        bareContacts G (K ∩ H) z = 0) ∧
      (∃ u ∈ H \ K, Bare G w u ∧ u ≠ v ∧
        u ∉ H.filter (fun x => spokes G H x = 7) ∧
        11 ≤ G.degree u ∧ bareDegree G u ≤ 8 ∧
        (Bare G y u → ∀ x, G.Adj y x → Bare G y x)) := by
  obtain ⟨w, hw, hw7, hw8, hOther, hOmitted, u, hu, hwu, huNeV,
      huNotMarks, huDegree, huGrade⟩ :=
    thirteen_ten_mle2_selected_mark_omission_and_mate
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hSum
    hSelected hm
  have hne : y ≠ w := by
    intro he
    subst y
    rw [hw7] at hy5
    omega
  have hy9 : bareDegree G y = 9 := hOther y hyK hne
  refine ⟨w, hw, hw7, hw8, hOther, hOmitted,
    u, hu, hwu, huNeV, huNotMarks, huDegree, huGrade, ?_⟩
  intro hyu
  exact thirteen_ten_nine_five_low_mate_pure_of_seven_spoke_cap
    hG hNo14 hAlpha hLow hGrade hH hSpokes (mem_inter.mp hyK).2 hy9 hy5
    (mem_sdiff.mp hu).1 hyu huGrade

#print axioms thirteen_ten_selected_mate_four_nine_low_mate_pure

end

end Erdos151.Order67.ElevenHighThirteen
