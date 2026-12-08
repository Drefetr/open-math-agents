import Order67ThirteenHighNineGradeSevenSpokesFour

/-!
# Beginning the `t = 4` grade-seven case at thirteen highs

Reference: `Erdos 151 Order 67 Proof.md`, lines 3310-3318.

At a grade-seven hub `u` with four low bare spokes, `u` has four high bare
neighbours.  This module proves the first structural exclusion of the case: no
independent nine-set can retain six bare neighbours of `u`.

Write `S = I ∩ H`, `T` for the grade-seven highs in `S`, and `U` for the highs
omitted by `I` other than `u`.  Retaining six bare neighbours gives bare excess
at least four, so the two grade-seven budget inequalities yield
`|S| + |T| ≥ 11` and `|S| + 3|T| ≤ 19`.  Every grade-seven selected high sends at
least three bare contacts into `U` (its fourth high bare neighbour is `u`), while
the omitted highs can absorb only `2|U|` plus the excess beyond `u`.  This forces
`3|T| ≤ 13 - |S| + |T|`, hence `|S| = 9`: the nine-set consists only of highs,
and so it retains at most `bareContacts G H u = 4` bare neighbours of `u`, a
contradiction.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem thirteen_bare_symm' {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzx, hzy⟩ => h.2 ⟨z, hzy, hzx⟩⟩

open Classical in
/-- At thirteen highs, a four-spoke grade-seven hub has no independent nine-set
retaining six bare neighbours. -/
theorem thirteen_nine_no_nine_retaining_six_of_four_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {u : Fin 67} (hu : u ∈ H) (hu4 : bareContacts G H u = 4)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hKeep : 6 ≤ bareContacts G I u) : False := by
  classical
  have huI : u ∉ I := by
    intro huI
    have hzero : bareContacts G I u = 0 := by
      change (I.filter (Bare G u)).card = 0
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hI huI (mem_filter.mp hw).1 (mem_filter.mp hw).2.1.ne (mem_filter.mp hw).2.1
    omega
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 7
  let U := (H \ I).erase u
  obtain ⟨hRaw, hMark⟩ := thirteen_nine_grade_seven_budgets hG hNo14 hH hAlpha hLowGrade
    hSpokes hGrade (d := 3) (fun v hv hv7 => by have := hSeven v hv hv7; omega) hI hI9
  change 52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card at hRaw
  change 52 + S.card + 3 * T.card ≤ 71 at hMark
  have hS9 : S.card ≤ 9 := (card_le_card inter_subset_left).trans_eq hI9
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hE4 : 4 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by omega
  have hST : 11 ≤ S.card + T.card := by omega
  have hMark19 : S.card + 3 * T.card ≤ 19 := by omega
  have hEbound : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ S.card + T.card - 7 := by
    omega
  have huHI : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hUcard : U.card + 1 = (H \ I).card := by
    dsimp [U]
    rw [card_erase_of_mem huHI]
    have hpos : 0 < (H \ I).card := card_pos.mpr ⟨u, huHI⟩
    omega
  have hHigh : (H \ I).card + S.card = 13 := by
    change (H \ I).card + (I ∩ H).card = 13
    rw [inter_comm I H, card_sdiff_add_card_inter, hH]
  have hUcard12 : U.card = 12 - S.card := by omega
  have hSend (x : Fin 67) (hx : x ∈ T) : 3 ≤ bareContacts G U x := by
    obtain ⟨hxS, hx7⟩ := mem_filter.mp hx
    have hxI : x ∈ I := (mem_inter.mp hxS).1
    have hxH : x ∈ H := (mem_inter.mp hxS).2
    have hSpoke := hSeven x hxH hx7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have hFour : 4 ≤ bareContacts G H x := by omega
    have hsub : H.filter (Bare G x) ⊆ insert u (U.filter (Bare G x)) := by
      intro z hz
      obtain ⟨hzH, hzx⟩ := mem_filter.mp hz
      have hzNotI : z ∉ I := fun hzI => hI hxI hzI hzx.1.ne hzx.1
      by_cases hzu : z = u
      · exact mem_insert.mpr (Or.inl hzu)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr
          ⟨mem_erase.mpr ⟨hzu, mem_sdiff.mpr ⟨hzH, hzNotI⟩⟩, hzx⟩))
    have hcard := card_le_card hsub
    have huNot : u ∉ U.filter (Bare G x) :=
      fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    rw [card_insert_of_notMem huNot] at hcard
    change bareContacts G H x ≤ bareContacts G U x + 1 at hcard
    change 3 ≤ bareContacts G U x
    omega
  have hLower : 3 * T.card ≤ ∑ w ∈ U, bareContacts G T w := by
    have hsum := sum_le_sum (s := T) hSend
    rw [sum_const, smul_eq_mul] at hsum
    have hcomm := sum_bareContacts_comm (G := G) U T
    rw [← hcomm] at hsum
    simpa [Nat.mul_comm] using hsum
  have hUpper : (∑ w ∈ U, bareContacts G T w) ≤
      2 * U.card + ∑ w ∈ U, (bareContacts G I w - 2) := by
    have hAt (w : Fin 67) (_ : w ∈ U) : bareContacts G T w ≤ 2 + (bareContacts G I w - 2) := by
      have hTI : T ⊆ I := fun x hx => (mem_inter.mp (mem_filter.mp hx).1).1
      have hle : bareContacts G T w ≤ bareContacts G I w :=
        card_le_card (filter_subset_filter (Bare G w) hTI)
      omega
    have hsum := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
    simpa [Nat.mul_comm] using hsum
  have hUex : (∑ w ∈ U, (bareContacts G I w - 2)) ≤
      (∑ v ∈ univ \ I, (bareContacts G I v - 2)) - (bareContacts G I u - 2) := by
    have hsub : U ⊆ (univ \ I).erase u := by
      intro w hw
      obtain ⟨hwu, hwHI⟩ := mem_erase.mp hw
      exact mem_erase.mpr ⟨hwu, mem_sdiff.mpr ⟨mem_univ w, (mem_sdiff.mp hwHI).2⟩⟩
    have hle := sum_le_sum_of_subset_of_nonneg
      (f := fun v => bareContacts G I v - 2) hsub (fun _ _ _ => Nat.zero_le _)
    have hsplit := sum_erase_add (univ \ I) (fun v => bareContacts G I v - 2)
      (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    omega
  have h3T : 3 * T.card ≤ 13 - S.card + T.card := by
    have h1 := hLower.trans hUpper
    have h2 := hUex
    have h3 := hEbound
    have hfU : 4 ≤ bareContacts G I u - 2 := by omega
    omega
  have hS9' : S.card = 9 := by omega
  have hIH : I ∩ H = I := by
    apply eq_of_subset_of_card_le inter_subset_left
    change I.card ≤ S.card
    rw [hI9]
    omega
  have hIle : I ⊆ H := fun x hx => (mem_inter.mp (hIH ▸ hx)).2
  have hle : bareContacts G I u ≤ bareContacts G H u :=
    card_le_card (filter_subset_filter (Bare G u) hIle)
  omega

#print axioms thirteen_nine_no_nine_retaining_six_of_four_spokes

open Classical in
/-- At thirteen highs, an independent nine-set retaining five bare neighbours of a
four-spoke grade-seven hub has width six with exactly four grade-seven selected
highs, namely the four high bare spokes of the hub; its excess is three, all at
the hub, and every other omitted high has exactly two bare contacts into it. -/
theorem thirteen_nine_four_spoke_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {u : Fin 67} (hu : u ∈ H) (hu4 : bareContacts G H u = 4)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (huI : u ∉ I) (hWidth : (I ∩ H).card ≤ 6)
    (hKeep : 5 ≤ bareContacts G I u) :
    (I ∩ H).card = 6 ∧
      ((I ∩ H).filter fun v => bareDegree G v = 7).card = 4 ∧
      (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 3 ∧
      (∀ z ∈ univ \ I, z ≠ u → bareContacts G I z ≤ 2) ∧
      ((I ∩ H).filter fun v => bareDegree G v = 7) = H.filter (Bare G u) ∧
      (∀ w ∈ (H \ I).erase u, bareContacts G I w = 2) ∧
      (∀ w ∈ (H \ I).erase u,
        bareContacts G ((I ∩ H).filter fun v => bareDegree G v = 7) w = 2) ∧
      (∀ t ∈ (I ∩ H).filter fun v => bareDegree G v = 7,
        bareContacts G ((H \ I).erase u) t = 3) := by
  classical
  let S := I ∩ H
  let T := S.filter fun v => bareDegree G v = 7
  let U := (H \ I).erase u
  obtain ⟨hRaw, hMark⟩ := thirteen_nine_grade_seven_budgets hG hNo14 hH hAlpha hLowGrade
    hSpokes hGrade (d := 3) (fun v hv hv7 => by have := hSeven v hv hv7; omega) hI hI9
  change 52 + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤ 45 + S.card + T.card at hRaw
  change 52 + S.card + 3 * T.card ≤ 71 at hMark
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
  have hS6 : S.card ≤ 6 := by simpa [S] using hWidth
  have hE3 : 3 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by omega
  have hST : 10 ≤ S.card + T.card := by omega
  have hMark19 : S.card + 3 * T.card ≤ 19 := by omega
  have hEnum : S.card = 6 ∧ T.card = 4 := by omega
  obtain ⟨hS6', hT4⟩ := hEnum
  have hE3eq : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = 3 := by omega
  have hUterm : bareContacts G I u - 2 = 3 := by omega
  have hConc (z : Fin 67) (hz : z ∈ (univ \ I).erase u) :
      bareContacts G I z ≤ 2 := by
    have hzle : bareContacts G I z - 2 ≤
        ∑ x ∈ (univ \ I).erase u, (bareContacts G I x - 2) :=
      single_le_sum (s := (univ \ I).erase u) (f := fun x => bareContacts G I x - 2)
        (fun _ _ => Nat.zero_le _) hz
    have hsplit := sum_erase_add (univ \ I) (fun v => bareContacts G I v - 2)
      (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    omega
  have hConcH (z : Fin 67) (hz : z ∈ univ \ I) (hzu : z ≠ u) : bareContacts G I z ≤ 2 :=
    hConc z (mem_erase.mpr ⟨hzu, hz⟩)
  have huHI : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hUcard : U.card + 1 = (H \ I).card := by
    dsimp [U]
    rw [card_erase_of_mem huHI]
    have hpos : 0 < (H \ I).card := card_pos.mpr ⟨u, huHI⟩
    omega
  have hHigh : (H \ I).card + S.card = 13 := by
    change (H \ I).card + (I ∩ H).card = 13
    rw [inter_comm I H, card_sdiff_add_card_inter, hH]
  have hUcard6 : U.card = 6 := by omega
  have hTsub : T ⊆ I := fun x hx => (mem_inter.mp (mem_filter.mp hx).1).1
  have hSend (x : Fin 67) (hx : x ∈ T) : 3 ≤ bareContacts G U x := by
    obtain ⟨hxS, hx7⟩ := mem_filter.mp hx
    have hxI : x ∈ I := (mem_inter.mp hxS).1
    have hxH : x ∈ H := (mem_inter.mp hxS).2
    have hSpoke := hSeven x hxH hx7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have hFour : 4 ≤ bareContacts G H x := by omega
    have hsub : H.filter (Bare G x) ⊆ insert u (U.filter (Bare G x)) := by
      intro z hz
      obtain ⟨hzH, hzx⟩ := mem_filter.mp hz
      have hzNotI : z ∉ I := fun hzI => hI hxI hzI hzx.1.ne hzx.1
      by_cases hzu : z = u
      · exact mem_insert.mpr (Or.inl hzu)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr
          ⟨mem_erase.mpr ⟨hzu, mem_sdiff.mpr ⟨hzH, hzNotI⟩⟩, hzx⟩))
    have hcard := card_le_card hsub
    have huNot : u ∉ U.filter (Bare G x) :=
      fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    rw [card_insert_of_notMem huNot] at hcard
    change bareContacts G H x ≤ bareContacts G U x + 1 at hcard
    change 3 ≤ bareContacts G U x
    omega
  have hLower : 3 * T.card ≤ ∑ w ∈ U, bareContacts G T w := by
    have hsum := sum_le_sum (s := T) hSend
    rw [sum_const, smul_eq_mul] at hsum
    have hcomm := sum_bareContacts_comm (G := G) U T
    rw [← hcomm] at hsum
    simpa [Nat.mul_comm] using hsum
  have hBoundT (x : Fin 67) (hx : x ∈ U) : bareContacts G T x ≤ 2 := by
    have h1 : bareContacts G T x ≤ bareContacts G I x := by
      change (T.filter (Bare G x)).card ≤ (I.filter (Bare G x)).card
      exact card_le_card (filter_subset_filter (Bare G x) hTsub)
    have hxHI : x ∈ H \ I := (mem_erase.mp hx).2
    have hxNotI : x ∉ I := (mem_sdiff.mp hxHI).2
    have hxu : x ≠ u := (mem_erase.mp hx).1
    exact h1.trans (hConcH x (mem_sdiff.mpr ⟨mem_univ x, hxNotI⟩) hxu)
  have hUpper : (∑ w ∈ U, bareContacts G T w) ≤ 12 := by
    have hEach : ∀ w ∈ U, bareContacts G T w ≤ 2 := fun w hw => hBoundT w hw
    have hsum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hUcard6] at hsum
    simpa using hsum
  have hEq12 : (∑ w ∈ U, bareContacts G T w) = 12 := by
    apply le_antisymm hUpper
    have h := hLower
    rw [hT4] at h
    simpa using h
  have hEachW (w : Fin 67) (hw : w ∈ U) : bareContacts G T w = 2 := by
    have hle : bareContacts G T w ≤ 2 := hBoundT w hw
    have hzero : (∑ w ∈ U, (2 - bareContacts G T w)) = 0 := by
      have hsum : (∑ w ∈ U, bareContacts G T w) +
          (∑ w ∈ U, (2 - bareContacts G T w)) = 2 * U.card := by
        rw [← sum_add_distrib]
        calc
          (∑ w ∈ U, (bareContacts G T w + (2 - bareContacts G T w))) =
              ∑ _w ∈ U, (2 : Nat) := by
            apply sum_congr rfl
            intro x hx
            have := hBoundT x hx
            omega
          _ = 2 * U.card := by simp [Nat.mul_comm]
      rw [hEq12, hUcard6] at hsum
      omega
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := U)
      (f := fun x => 2 - bareContacts G T x) (fun _ _ => Nat.zero_le _)).mp hzero
    have := hall w hw
    omega
  have hW2 (w : Fin 67) (hw : w ∈ U) : bareContacts G I w = 2 := by
    have hwHI : w ∈ H \ I := mem_erase.mp hw |>.2
    have hwNotI : w ∉ I := (mem_sdiff.mp hwHI).2
    have hwu : w ≠ u := (mem_erase.mp hw).1
    have h1 : bareContacts G T w ≤ bareContacts G I w :=
      card_le_card (filter_subset_filter (Bare G w) hTsub)
    have h2 : bareContacts G I w ≤ 2 :=
      hConcH w (mem_sdiff.mpr ⟨mem_univ w, hwNotI⟩) hwu
    have h3 := hEachW w hw
    omega
  have hEachT (t : Fin 67) (ht : t ∈ T) : bareContacts G U t = 3 := by
    have hge := hSend t ht
    have hzero : (∑ x ∈ T, (bareContacts G U x - 3)) = 0 := by
      have hsum : (∑ x ∈ T, (bareContacts G U x - 3)) + (∑ _x ∈ T, (3 : Nat)) =
          ∑ x ∈ T, bareContacts G U x := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro x hx
        have := hSend x hx
        omega
      have hcomm := sum_bareContacts_comm (G := G) U T
      have hTsum : (∑ x ∈ T, bareContacts G U x) = 12 := by
        rw [← hcomm]
        exact hEq12
      rw [sum_const, smul_eq_mul, hT4] at hsum
      omega
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (s := T)
      (f := fun x => bareContacts G U x - 3) (fun _ _ => Nat.zero_le _)).mp hzero
    have := hall t ht
    omega
  have hBareU (t : Fin 67) (ht : t ∈ T) : Bare G u t := by
    obtain ⟨htS, ht7⟩ := mem_filter.mp ht
    have htI : t ∈ I := (mem_inter.mp htS).1
    have htH : t ∈ H := (mem_inter.mp htS).2
    have hSpoke := hSeven t htH ht7
    have hSplit := bare_grade_spoke_split (G := G) (H := H) t
    have hFour : 4 ≤ bareContacts G H t := by omega
    have hsub : H.filter (Bare G t) ⊆ insert u (U.filter (Bare G t)) := by
      intro z hz
      obtain ⟨hzH, hzt⟩ := mem_filter.mp hz
      have hzNotI : z ∉ I := fun hzI => hI htI hzI hzt.1.ne hzt.1
      by_cases hzu : z = u
      · exact mem_insert.mpr (Or.inl hzu)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr
          ⟨mem_erase.mpr ⟨hzu, mem_sdiff.mpr ⟨hzH, hzNotI⟩⟩, hzt⟩))
    have huNot : u ∉ U.filter (Bare G t) :=
      fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    have hEqSet : H.filter (Bare G t) = insert u (U.filter (Bare G t)) := by
      apply eq_of_subset_of_card_le hsub
      rw [card_insert_of_notMem huNot]
      change bareContacts G U t + 1 ≤ bareContacts G H t
      rw [hEachT t ht]
      omega
    have hmem : u ∈ H.filter (Bare G t) := by
      rw [hEqSet]
      exact mem_insert_self _ _
    exact thirteen_bare_symm' (mem_filter.mp hmem).2
  have hTeq : T = H.filter (Bare G u) := by
    apply eq_of_subset_of_card_le
    · intro t ht
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp ht).1).2, hBareU t ht⟩
    · change (H.filter (Bare G u)).card ≤ T.card
      rw [hT4]
      exact hu4.le
  refine ⟨by simpa [S] using hS6', by simpa [T] using hT4, hE3eq, ?_,
    by simpa [T, S] using hTeq, ?_, ?_, ?_⟩
  · intro z hz hzu
    exact hConcH z hz hzu
  · intro w hw
    exact hW2 w (by simpa [U] using hw)
  · intro w hw
    exact hEachW w (by simpa [U] using hw)
  · intro t ht
    exact hEachT t (by simpa [T, S] using ht)

#print axioms thirteen_nine_four_spoke_profile

open Classical in
/-- At thirteen highs, if a grade-seven high `s` has four high bare spokes, then
its seven bare neighbours form a maximal independent set: no independent set
containing all of them has more than seven vertices. -/
theorem thirteen_nine_no_eight_containing_bare_neighbors
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {s : Fin 67} (hs : s ∈ H) (hs7 : bareDegree G s = 7) (hs4 : bareContacts G H s = 4) :
    ∀ T : Finset (Fin 67), (univ.filter (Bare G s)) ⊆ T → G.IsIndepSet T → T.card ≤ 7 := by
  classical
  intro T hAT hT
  let A := (univ : Finset (Fin 67)).filter (Bare G s)
  have hAcard : A.card = 7 := by simpa [A, bareDegree] using hs7
  have hsT : s ∉ T := by
    intro hsT
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact hT hsT (hAT ha) (mem_filter.mp ha).2.1.ne (mem_filter.mp ha).2.1
  by_contra! hBig
  have hdiffpos : 0 < (T \ A).card := by
    have hsub : A ⊆ T := hAT
    have hpart := card_sdiff_add_card_inter T A
    rw [inter_eq_right.mpr hsub] at hpart
    omega
  obtain ⟨b, hb⟩ := card_pos.mp hdiffpos
  obtain ⟨hbT, hbA⟩ := mem_sdiff.mp hb
  let M := insert b A
  have hMT : M ⊆ T := insert_subset hbT hAT
  have hMind : G.IsIndepSet M := hT.mono (coe_subset.mpr hMT)
  have hM8 : M.card = 8 := by
    change (insert b A).card = 8
    rw [card_insert_of_notMem hbA, hAcard]
  obtain ⟨L, m, hL, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hMind
  have hBounds := enlargement_chain_bounds hChain
  have hLmax := hL.card_le_indepNum
  have hLcard : L.card = 8 + m := by rw [hBounds.1, hM8]
  have hm : m ≤ 1 := by omega
  have hAM : A ⊆ M := subset_insert b A
  have hretain : 7 - m ≤ (A ∩ L).card := by
    have hsub : A \ L ⊆ M \ L := by
      intro x hx
      exact mem_sdiff.mpr ⟨hAM (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    have hlost : (A \ L).card ≤ m := (card_le_card hsub).trans hBounds.2.1
    have hpart := card_sdiff_add_card_inter A L
    omega
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  interval_cases m
  · have hLMeq : L = M := by cases hChain; rfl
    have hsL : s ∉ L := by rw [hLMeq]; exact fun h => hsT (hMT h)
    have hcontact : 7 ≤ bareContacts G L s := by
      have hAsub : A ⊆ L := by rw [hLMeq]; exact hAM
      have hsub : A ⊆ L.filter (Bare G s) := fun x hx =>
        mem_filter.mpr ⟨hAsub hx, (mem_filter.mp hx).2⟩
      exact hAcard ▸ card_le_card hsub
    have hExc : 5 ≤ ∑ z ∈ univ \ L, (bareContacts G L z - 2) := by
      have hmem : s ∈ univ \ L := mem_sdiff.mpr ⟨mem_univ s, hsL⟩
      have hsingle := single_le_sum (s := univ \ L)
        (f := fun z => bareContacts G L z - 2) (fun _ _ => Nat.zero_le _) hmem
      omega
    have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) hG hL hLocal
      (empty_subset _) (by simp) (fun v _ => hDegree v)
    have hL8 : L.card = 8 := by omega
    rw [hL8] at hBudget
    simp only [card_empty, add_zero] at hBudget
    omega
  · have hL9 : L.card = 9 := by omega
    have hkeep : 6 ≤ bareContacts G L s := by
      have hsub : A ∩ L ⊆ L.filter (Bare G s) := fun x hx =>
        mem_filter.mpr ⟨(mem_inter.mp hx).2, (mem_filter.mp (mem_inter.mp hx).1).2⟩
      have hg : (A ∩ L).card ≤ (L.filter (Bare G s)).card := card_le_card hsub
      change 6 ≤ (L.filter (Bare G s)).card
      omega
    exact thirteen_nine_no_nine_retaining_six_of_four_spokes hG hNo14 hH hAlpha hLowGrade
      hSpokes hGrade hSeven hs hs4 hL hL9 hkeep

#print axioms thirteen_nine_no_eight_containing_bare_neighbors

end Erdos151.Order67.ElevenHighThirteen
