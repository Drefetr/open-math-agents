import Order67ThirteenHighElevenZeroSixSpokeAllOldPrivateEquality
import Order67ThirteenHighElevenZeroSixSpokeAllOldSlotCap

/-! The all-old six-spoke row has exactly six retained private holders. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (fiber oneContact ordinaryContacts)

open Classical in
theorem rank_eleven_all_old_nine_six_holders_exactly_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6) :
    (Finset.filter (fun x => ∃ a ∈ bareRow G u \ H,
      OrdinaryPrivateAt G (bareRow G u) a x) ((H \ bareRow G u).erase u)).card = 6 := by
  let A := bareRow G u
  let S := A ∩ H
  let O := univ \ A
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  obtain ⟨_, hE0, hRlo, hRhi, _, _, _, _, _⟩ :=
    rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  change 6 ≤ R.card at hRlo
  change R.card ≤ 7 at hRhi
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS3 : S.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hW9 : W.card = 9 := by
    have h := card_sdiff_add_card_inter H A
    rw [inter_comm H A] at h
    change (H \ A).card + S.card = H.card at h
    have hW := card_erase_add_one (mem_sdiff.mpr ⟨hu,huA⟩)
    change W.card + 1 = (H \ A).card at hW
    omega
  let D := W \ R
  have hRD : R ⊆ W := filter_subset _ _
  have hD : D.card + R.card = 9 := by
    change (W \ R).card + R.card = 9
    rw [card_sdiff_add_card_eq_card hRD, hW9]
  have hCuts (s : Fin 67) (hs : s ∈ S) : bareContacts G D s + 1 + spokes G H s = 9 := by
    obtain ⟨hsA, hsH⟩ := mem_inter.mp hs
    have hus := (mem_filter.mp hsA).2
    have hsu : Bare G s u := ⟨hus.1.symm, fun ⟨z, hzs, hzu⟩ => hus.2 ⟨z, hzu, hzs⟩⟩
    have he : H.filter (Bare G s) = insert u (D.filter (Bare G s)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxH, hxs⟩ := mem_filter.mp hx
        by_cases hxU : x = u
        · exact mem_insert.mpr (Or.inl hxU)
        have hxA : x ∉ A := fun h => hA hsA h hxs.1.ne hxs.1
        have hxW : x ∈ W := mem_erase.mpr ⟨hxU, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
        have hxR : x ∉ R := by
          intro h
          obtain ⟨a, ha, hPriv⟩ := (mem_filter.mp h).2
          exact hPriv.2.2 s hsA (fun h => (mem_sdiff.mp ha).2 (h ▸ hsH)) hxs.1.symm
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxW, hxR⟩, hxs⟩)
      · intro hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hu, hsu⟩
        · obtain ⟨hxD, hxs⟩ := mem_filter.mp hx
          have hxH := (mem_sdiff.mp (mem_erase.mp (mem_sdiff.mp hxD).1).2).1
          exact mem_filter.mpr ⟨hxH, hxs⟩
    have huF : u ∉ D.filter (Bare G s) := fun h =>
      (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1 rfl
    obtain ⟨h1, h2⟩ := bare_row_cut (G := G) (H := H) s
    rw [h2] at h1
    change (H.filter (Bare G s)).card + _ = _ at h1
    rw [he, card_insert_of_notMem huF, (hPure s hs).2] at h1
    exact h1
  have hRle6 : R.card ≤ 6 := by
    by_contra hn
    have hR7 : R.card = 7 := by omega
    have hD2 : D.card = 2 := by omega
    have hCross : (∑ s ∈ S, bareContacts G D s) = 6 := by
      calc
        _ = ∑ s ∈ S, 2 := by
          apply sum_congr rfl
          intro s hs
          have hc := hCuts s hs
          have hs6 := hAllSix s hs
          omega
        _ = 2 * S.card := by rw [sum_const, smul_eq_mul]; omega
        _ = 6 := by omega
    have hSwap := sum_bareContacts_comm (G := G) S D
    rw [hCross] at hSwap
    obtain ⟨w, hw, hThree⟩ : ∃ w ∈ D, 3 ≤ bareContacts G S w := by
      by_contra! hn
      have hSum := sum_le_sum (s := D) (f := bareContacts G S) (g := fun _ => 2)
        (fun x hx => by have hh := hn x hx; omega)
      rw [sum_const, smul_eq_mul, hD2] at hSum
      omega
    have hwW := (mem_sdiff.mp hw).1
    have hwO : w ∈ O.erase u := mem_erase.mpr ⟨(mem_erase.mp hwW).1,
      mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_erase.mp hwW).2).2⟩⟩
    have hContact : bareContacts G S w ≤ ordinaryContacts G A w := by
      apply card_le_card
      intro x hx
      obtain ⟨hxS, hBare⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_inter.mp hxS).1, hBare.1⟩
    have hOne := single_le_sum (s := O.erase u)
      (f := fun x => ordinaryContacts G A x - 2) (fun _ _ => Nat.zero_le _) hwO
    change ordinaryContacts G A w - 2 ≤ _ at hOne
    rw [hE0] at hOne
    have hOrd : 3 ≤ ordinaryContacts G A w := hThree.trans hContact
    omega
  have hRge6 : 6 ≤ R.card := by omega
  have : R.card = 6 := by omega
  exact this

open Classical in
theorem rank_eleven_all_old_nine_six_seven_holders_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6)
    (hR7 : (Finset.filter (fun x => ∃ b ∈ bareRow G u \ H,
      OrdinaryPrivateAt G (bareRow G u) b x) ((H \ bareRow G u).erase u)).card = 7) :
    False := by
  have hR6 := rank_eleven_all_old_nine_six_holders_exactly_six
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  change (Finset.filter (fun x => ∃ b ∈ bareRow G u \ H,
    OrdinaryPrivateAt G (bareRow G u) b x) ((H \ bareRow G u).erase u)).card = 6 at hR6
  omega

open Classical in
theorem rank_eleven_all_old_exact_six_holder_fiber_composition
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6) :
    ∀ a ∈ bareRow G u \ H,
      ((fiber G (bareRow G u) (univ \ bareRow G u) a).card = 2 ∧
        (fiber G (bareRow G u)
          (((H \ bareRow G u).erase u).filter (fun x => ∃ b ∈ bareRow G u \ H,
            OrdinaryPrivateAt G (bareRow G u) b x)) a).card = 0) ∨
      ((fiber G (bareRow G u) (univ \ bareRow G u) a).card = 3 ∧
        (fiber G (bareRow G u)
          (((H \ bareRow G u).erase u).filter (fun x => ∃ b ∈ bareRow G u \ H,
            OrdinaryPrivateAt G (bareRow G u) b x)) a).card = 2) := by
  let A := bareRow G u
  let L := A \ H
  let O := univ \ A
  let R := ((H \ A).erase u).filter (fun x => ∃ b ∈ L, OrdinaryPrivateAt G A b x)
  let p (a : Fin 67) := (fiber G A O a).card
  let q (a : Fin 67) := (fiber G A R a).card
  have hL6 : L.card = 6 := by
    have hS := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    let S := A ∩ H
    change S.card + spokes G H u = bareDegree G u at hS
    have hS3 : S.card = 3 := by omega
    have hDiff := card_sdiff_add_card_inter A H
    change L.card + S.card = A.card at hDiff
    have hA9 := (TwelveHighUpper.bare_row_card u).trans hu9
    change A.card = 9 at hA9
    omega
  obtain ⟨_, _, _, _, hp, _, _, ⟨hBound, hSumEq⟩⟩ :=
    rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  change (∑ a ∈ L, (fiber G A R a).card) = R.card at hSumEq
  have hR6 := rank_eleven_all_old_nine_six_holders_exactly_six
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  change R.card = 6 at hR6
  rw [hR6] at hSumEq
  have hBound' : ∀ a ∈ L, 2 * p a ≤ 4 + q a := by
    intro a ha
    exact hBound a ha
  have hQ3 (a : Fin 67) (ha : a ∈ L) : q a ≤ 3 := by
    have haA := (mem_sdiff.mp ha).1
    have haH := (mem_sdiff.mp ha).2
    have hCap := rank_eleven_all_old_low_slot_high_fiber_card_le_three
      c hH hAlpha hSp hGrade hu hu9 hu6 haA haH
    have hSub : fiber G A R a ⊆ fiber G A (H \ A) a := by
      intro x hx
      obtain ⟨hxR, hxContact⟩ := mem_filter.mp hx
      have hxW := (mem_filter.mp hxR).1
      have hxCut := (mem_erase.mp hxW).2
      have hxHigh := (mem_sdiff.mp hxCut).1
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxHigh, (mem_sdiff.mp hxCut).2⟩, hxContact⟩
    have hCard := card_le_card hSub
    change q a ≤ 3
    exact hCard.trans hCap
  have hQsum : (∑ a ∈ L, q a) = 6 := by
    simpa [q] using hSumEq
  have hClass := rank_eleven_all_old_six_slot_slack_classification
    L p q hL6 hBound' hp (by omega) (by omega)
  rcases hClass with ⟨_, hTight⟩ | ⟨hq7, _⟩
  · intro a ha
    have hqa : q a = 0 ∨ q a = 2 := by
      have h := hTight a ha
      have hq := hQ3 a ha
      omega
    have hpa : p a = 2 ∨ p a = 3 := by
      have h := hTight a ha
      rcases hqa with h0 | h2 <;> omega
    change ((fiber G A O a).card = 2 ∧ (fiber G A R a).card = 0) ∨
      ((fiber G A O a).card = 3 ∧ (fiber G A R a).card = 2)
    rcases hqa with h0 | h2
    · left
      rcases hpa with hp2 | hp3
      · change (fiber G A O a).card = 2 at hp2
        change (fiber G A R a).card = 0 at h0
        exact ⟨hp2, h0⟩
      · change (fiber G A O a).card = 3 at hp3
        change (fiber G A R a).card = 0 at h0
        have hEq := hTight a ha
        change 2 * (fiber G A O a).card = 4 + (fiber G A R a).card at hEq
        omega
    · right
      rcases hpa with hp2 | hp3
      · change (fiber G A O a).card = 2 at hp2
        change (fiber G A R a).card = 2 at h2
        have hEq := hTight a ha
        change 2 * (fiber G A O a).card = 4 + (fiber G A R a).card at hEq
        omega
      · change (fiber G A O a).card = 3 at hp3
        change (fiber G A R a).card = 2 at h2
        exact ⟨hp3, h2⟩
  · omega

open Classical in
theorem rank_eleven_all_old_exactly_three_gain_fibers
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6) :
    (Finset.filter (fun a => (fiber G (bareRow G u) (univ \ bareRow G u) a).card = 3)
      (bareRow G u \ H)).card = 3 := by
  let A := bareRow G u
  let L := A \ H
  let O := univ \ A
  let R := ((H \ A).erase u).filter (fun x => ∃ b ∈ L, OrdinaryPrivateAt G A b x)
  let q (a : Fin 67) := (fiber G A R a).card
  have hComp := rank_eleven_all_old_exact_six_holder_fiber_composition
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hQVals (a : Fin 67) (ha : a ∈ L) : q a = 0 ∨ q a = 2 := by
    have h := hComp a ha
    rcases h with ⟨_, h0⟩ | ⟨_, h2⟩
    · left
      exact h0
    · right
      exact h2
  obtain ⟨_, _, _, _, _, _, _, _, hSumEq⟩ :=
    rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  change (∑ a ∈ L, q a) = R.card at hSumEq
  have hR6 := rank_eleven_all_old_nine_six_holders_exactly_six
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  change R.card = 6 at hR6
  rw [hR6] at hSumEq
  let T := L.filter (fun a => q a = 2)
  have hSplit := sum_filter_add_sum_filter_not (s := L)
    (p := fun a => q a = 2) (f := q)
  change (∑ a ∈ T, q a) +
    (∑ a ∈ L.filter (fun a => q a ≠ 2), q a) = (∑ a ∈ L, q a) at hSplit
  have hTsum : (∑ a ∈ T, q a) = 2 * T.card := by
    calc
      _ = ∑ _a ∈ T, (2 : ℕ) := by
        apply sum_congr rfl
        intro a ha
        exact (mem_filter.mp ha).2
      _ = 2 * T.card := by rw [sum_const, smul_eq_mul]; omega
  have hOther : (∑ a ∈ L.filter (fun a => q a ≠ 2), q a) = 0 := by
    apply sum_eq_zero
    intro a ha
    have haL := (mem_filter.mp ha).1
    rcases hQVals a haL with h0 | h2
    · exact h0
    · exact False.elim ((mem_filter.mp ha).2 h2)
  rw [hTsum, hOther] at hSplit
  have hT3 : T.card = 3 := by omega
  have hTmatches : T = L.filter (fun a => (fiber G A O a).card = 3) := by
    ext a
    simp only [T, mem_filter]
    constructor
    · rintro ⟨ha, hq2⟩
      have hh := hComp a ha
      rcases hh with ⟨hp2, hq0⟩ | ⟨hp3, hq2'⟩
      · change (fiber G A R a).card = 2 at hq2
        change (fiber G A R a).card = 0 at hq0
        omega
      · exact ⟨ha, hp3⟩
    · rintro ⟨ha, hp3⟩
      have hh := hComp a ha
      rcases hh with ⟨hp2, hq0⟩ | ⟨hp3', hq2⟩
      · change (fiber G A O a).card = 3 at hp3
        change (fiber G A O a).card = 2 at hp2
        omega
      · exact ⟨ha, by change q a = 2; exact hq2⟩
  have hGoal : (L.filter (fun a => (fiber G A O a).card = 3)).card = 3 := by
    rw [← hTmatches]
    exact hT3
  simpa [A, L, O] using hGoal

open Classical in
theorem rank_eleven_all_old_nine_six_matched_coholder_cut
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hPure : ∀ x ∈ bareRow G u ∩ H, PureAt G x ∧ bareDegree G x = 9)
    (hAllSix : ∀ x ∈ bareRow G u ∩ H, spokes G H x = 6) :
    let A := bareRow G u
    let S := A ∩ H
    let W := (H \ A).erase u
    let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
    let D := W \ R
    D.card = 3 ∧
      (∀ s ∈ S, bareContacts G D s = 2) ∧
      (∀ w ∈ D, bareContacts G S w = 2) ∧
      (∀ s ∈ S, (D.filter (fun w => ¬ Bare G s w)).card = 1) ∧
      (∀ w ∈ D, (S.filter (fun s => ¬ Bare G w s)).card = 1) := by
  dsimp
  let A := bareRow G u
  let S := A ∩ H
  let O := univ \ A
  let W := (H \ A).erase u
  let R := W.filter (fun x => ∃ a ∈ A \ H, OrdinaryPrivateAt G A a x)
  let D := W \ R
  obtain ⟨_, hE0, _, _, _, _, _, _, _⟩ :=
    rank_eleven_six_spoke_all_old_nine_six_exact_private_profile
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hEzero : (∑ x ∈ O.erase u, (ordinaryContacts G A x - 2)) = 0 := by
    simpa only [A, O] using hE0
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS3 : S.card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hW9 : W.card = 9 := by
    have h := card_sdiff_add_card_inter H A
    rw [inter_comm H A] at h
    change (H \ A).card + S.card = H.card at h
    have hW := card_erase_add_one (mem_sdiff.mpr ⟨hu, huA⟩)
    change W.card + 1 = (H \ A).card at hW
    omega
  have hR6 := rank_eleven_all_old_nine_six_holders_exactly_six
    c hH hAlpha hSp hGrade hu hu9 hu6 hPure hAllSix
  have hD3 : D.card = 3 := by
    have hRD : R ⊆ W := filter_subset _ _
    have h := card_sdiff_add_card_eq_card hRD
    change D.card + R.card = W.card at h
    rw [hR6, hW9] at h
    omega
  have hCuts (s : Fin 67) (hs : s ∈ S) : bareContacts G D s + 1 + spokes G H s = 9 := by
    obtain ⟨hsA, _⟩ := mem_inter.mp hs
    have hus := (mem_filter.mp hsA).2
    have hsu : Bare G s u := ⟨hus.1.symm, fun ⟨z, hzs, hzu⟩ => hus.2 ⟨z, hzu, hzs⟩⟩
    have he : H.filter (Bare G s) = insert u (D.filter (Bare G s)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxH, hxs⟩ := mem_filter.mp hx
        by_cases hxU : x = u
        · exact mem_insert.mpr (Or.inl hxU)
        have hxA : x ∉ A := fun h => hA hsA h hxs.1.ne hxs.1
        have hxW : x ∈ W := mem_erase.mpr ⟨hxU, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
        have hxR : x ∉ R := by
          intro h
          obtain ⟨a, ha, hPriv⟩ := (mem_filter.mp h).2
          exact hPriv.2.2 s hsA (fun h => (mem_sdiff.mp ha).2 (h ▸ (mem_inter.mp hs).2)) hxs.1.symm
        exact mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxW, hxR⟩, hxs⟩)
      · intro hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hu, hsu⟩
        · obtain ⟨hxD, hxs⟩ := mem_filter.mp hx
          have hxH := (mem_sdiff.mp (mem_erase.mp (mem_sdiff.mp hxD).1).2).1
          exact mem_filter.mpr ⟨hxH, hxs⟩
    have huF : u ∉ D.filter (Bare G s) := fun h =>
      (mem_erase.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1 rfl
    obtain ⟨h1, h2⟩ := bare_row_cut (G := G) (H := H) s
    rw [h2] at h1
    change (H.filter (Bare G s)).card + _ = _ at h1
    rw [he, card_insert_of_notMem huF, (hPure s hs).2] at h1
    exact h1
  have hCross : (∑ s ∈ S, bareContacts G D s) = 6 := by
    calc
      _ = ∑ s ∈ S, 2 := by
        apply sum_congr rfl
        intro s hs
        have hc := hCuts s hs
        have hs6 := hAllSix s hs
        omega
      _ = 2 * S.card := by rw [sum_const, smul_eq_mul]; omega
      _ = 6 := by omega
  have hSwap := sum_bareContacts_comm (G := G) S D
  have hAcross : (∑ w ∈ D, bareContacts G S w) = 6 := by omega
  have hContact (w : Fin 67) : bareContacts G S w ≤ ordinaryContacts G A w := by
    apply card_le_card
    intro x hx
    obtain ⟨hxS, hBare⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_inter.mp hxS).1, hBare.1⟩
  have hOrdUpper (w : Fin 67) (hw : w ∈ D) : ordinaryContacts G A w ≤ 2 := by
    have hwO : w ∈ O.erase u := mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hw).1).1,
      mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_erase.mp (mem_sdiff.mp hw).1).2).2⟩⟩
    have hExcess := single_le_sum (s := O.erase u)
      (f := fun x => ordinaryContacts G A x - 2) (fun _ _ => Nat.zero_le _) hwO
    change ordinaryContacts G A w - 2 ≤ _ at hExcess
    change ordinaryContacts G A w - 2 ≤ (∑ x ∈ O.erase u, (ordinaryContacts G A x - 2)) at hExcess
    rw [hEzero] at hExcess
    omega
  have hLeft : ∀ s ∈ S, bareContacts G D s = 2 := by
    intro s hs
    have h := hCuts s hs
    have hs6 := hAllSix s hs
    omega
  have hRight : ∀ w ∈ D, bareContacts G S w = 2 := by
    intro w hw
    have hbound := hContact w
    have hUpper : bareContacts G S w ≤ 2 := by
      have hh := hOrdUpper w hw
      omega
    have hrest := sum_le_sum (s := D.erase w) (f := bareContacts G S)
      (g := fun _ => 2) (fun z hz => by
        have hh := hOrdUpper z (mem_of_mem_erase hz)
        have hct := hContact z
        omega)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hw] at hrest
    have hsplit := sum_erase_add D (bareContacts G S) hw
    rw [hAcross] at hsplit
    have hLower : 2 ≤ bareContacts G S w := by
      by_contra hn
      have hSmall : bareContacts G S w ≤ 1 := by omega
      omega
    omega
  have hMissS (s : Fin 67) (hs : s ∈ S) : (D.filter (fun w => ¬ Bare G s w)).card = 1 := by
    have hParts := card_filter_add_card_filter_not (s := D) (fun w => Bare G s w)
    change (D.filter (Bare G s)).card + (D.filter (fun w => ¬ Bare G s w)).card = D.card at hParts
    have hCut := hLeft s hs
    change (D.filter (Bare G s)).card = 2 at hCut
    rw [hCut, hD3] at hParts
    omega
  have hMissW (w : Fin 67) (hw : w ∈ D) : (S.filter (fun s => ¬ Bare G w s)).card = 1 := by
    have hParts := card_filter_add_card_filter_not (s := S) (fun s => Bare G w s)
    change (S.filter (Bare G w)).card + (S.filter (fun s => ¬ Bare G w s)).card = S.card at hParts
    have hCut := hRight w hw
    change (S.filter (Bare G w)).card = 2 at hCut
    rw [hCut, hS3] at hParts
    omega
  exact ⟨hD3, hLeft, hRight, hMissS, hMissW⟩

end Erdos151.Order67
