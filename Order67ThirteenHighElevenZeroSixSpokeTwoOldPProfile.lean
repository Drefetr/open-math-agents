import Order67ThirteenHighElevenZeroSixSpokeNineSixSuccessor
import Order67ThirteenHighElevenZeroSixSpokeNineSixTwoPure
import Order67ThirteenHighElevenZeroSixSpokeEightFiveMates

/-! A successor retaining two old nine-six anchors has forced entering grades. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_six_spoke_two_old_p_eight_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u a b z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hOld : bareRow G u ∩ H = {a, b, z}) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (ha9 : bareDegree G a = 9) (ha6 : spokes G H a = 6)
    (hb9 : bareDegree G b = 9) (hb6 : spokes G H b = 6)
    (hz8 : bareDegree G z = 8) :
    (∀ x ∈ (J ∩ H) \ (bareRow G u ∩ H), bareDegree G x = 9) ∧
      (∑ x ∈ (J ∩ H) \ (bareRow G u ∩ H), (6 - spokes G H x)) +
        (6 - spokes G H z) ≤ 3 := by
  let S := bareRow G u ∩ H
  let T := J ∩ H
  let V := T \ S
  have hProfile := rank_eleven_six_spoke_nine_six_step_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  obtain ⟨_, hT5, hKeep, _, _, hDef⟩ := hProfile
  change T.card = 5 at hT5
  have hS3 : S.card = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hKeepT : S ⊆ T := by
    intro x hx
    exact mem_inter.mpr ⟨hKeep hx, (mem_inter.mp hx).2⟩
  have hOldSum : (∑ x ∈ S, bareDegree G x) = 26 := by
    change (∑ x ∈ bareRow G u ∩ H, bareDegree G x) = 26
    rw [hOld, sum_insert (by simp [hab, haz]), sum_insert (by simp [hbz]), sum_singleton]
    omega
  have hV2 : V.card = 2 := by
    have hCard := card_sdiff_add_card_eq_card hKeepT
    change V.card + S.card = T.card at hCard
    omega
  have hHighSplit := sum_sdiff (f := fun x => bareDegree G x) hKeepT
  change (∑ x ∈ V, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ T, bareDegree G x at hHighSplit
  have hHighTotal := rank_eleven_six_spoke_nine_six_step_high_sum
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  change 44 ≤ (∑ x ∈ T, bareDegree G x) at hHighTotal
  have hVSum : (∑ x ∈ V, bareDegree G x) = 18 := by
    have hUpper := sum_le_sum (s := V) (g := fun _ => 9)
      (fun x hx => hGrade x (mem_inter.mp (mem_sdiff.mp hx).1).2)
    rw [sum_const, smul_eq_mul, hV2] at hUpper
    have hVLower : 18 ≤ (∑ x ∈ V, bareDegree G x) := by omega
    omega
  have hVGrade (x : Fin 67) (hx : x ∈ V) : bareDegree G x = 9 := by
    have hErase := sum_erase_add V (fun y => bareDegree G y) hx
    rw [← hErase] at hVSum
    have hxH : x ∈ H := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hxUp := hGrade x hxH
    have hOtherCard : (V.erase x).card = 1 := by
      rw [card_erase_of_mem hx, hV2]
    have hOtherSum := sum_le_sum (s := V.erase x) (g := fun _ => 9)
      (fun y hy => hGrade y (mem_inter.mp (mem_sdiff.mp (mem_of_mem_erase hy)).1).2)
    rw [sum_const, smul_eq_mul, hOtherCard] at hOtherSum
    norm_num at hOtherSum
    omega
  have hDefSplit := sum_sdiff (f := fun x => 6 - spokes G H x) hKeepT
  change (∑ x ∈ V, (6 - spokes G H x)) +
      (∑ x ∈ S, (6 - spokes G H x)) =
    ∑ x ∈ T, (6 - spokes G H x) at hDefSplit
  have hOldDef : (∑ x ∈ S, (6 - spokes G H x)) = 6 - spokes G H z := by
    change (∑ x ∈ bareRow G u ∩ H, (6 - spokes G H x)) = 6 - spokes G H z
    rw [hOld, sum_insert (by simp [hab, haz]), sum_insert (by simp [hbz]), sum_singleton]
    omega
  constructor
  · exact fun x hx => hVGrade x hx
  · change (∑ x ∈ T, (6 - spokes G H x)) ≤ 3 at hDef
    rw [← hDefSplit, hOldDef] at hDef
    exact hDef

open Classical in
theorem rank_eleven_six_spoke_two_old_p_eight_profile_external_mate
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u a b z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hOld : bareRow G u ∩ H = {a, b, z}) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (ha9 : bareDegree G a = 9) (ha6 : spokes G H a = 6)
    (hb9 : bareDegree G b = 9) (hb6 : spokes G H b = 6)
    (hz8 : bareDegree G z = 8)
    (hNewNotP : ∀ x ∈ (J ∩ H) \ (bareRow G u ∩ H),
      ¬ (bareDegree G x = 9 ∧ spokes G H x = 6)) :
    ∃ q ∈ bareRow G z ∩ H, q ≠ u ∧ bareDegree G q = 9 ∧ spokes G H q = 6 := by
  let S := bareRow G u ∩ H
  let T := J ∩ H
  let V := T \ S
  obtain ⟨hNewGrade, hBudget⟩ := rank_eleven_six_spoke_two_old_p_eight_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep hOld hab haz hbz ha9 ha6 hb9 hb6 hz8
  have hProfile := rank_eleven_six_spoke_nine_six_step_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  obtain ⟨_, hT5, hKeep, _, _, hDef⟩ := hProfile
  change T.card = 5 at hT5
  have hS3 : S.card = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hKeepT : S ⊆ T := by
    intro x hx
    exact mem_inter.mpr ⟨hKeep hx, (mem_inter.mp hx).2⟩
  have hV2 : V.card = 2 := by
    have hCard := card_sdiff_add_card_eq_card hKeepT
    change V.card + S.card = T.card at hCard
    omega
  have hVdef : 2 ≤ (∑ x ∈ V, (6 - spokes G H x)) := by
    have hEach (x : Fin 67) (hx : x ∈ V) : 1 ≤ 6 - spokes G H x := by
      have hx9 := hNewGrade x hx
      have hNot6 := hNewNotP x hx
      have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
      have hs := hSp x hxH
      have hSp5 : spokes G H x ≤ 5 := by
        by_contra! h
        exact hNot6 ⟨hx9, by omega⟩
      omega
    have h := sum_le_sum (s := V) (f := fun _ => 1) (g := fun x => 6 - spokes G H x) hEach
    rw [sum_const, smul_eq_mul, mul_one, hV2] at h
    exact h
  have hzLow : 5 ≤ spokes G H z := by
    have h := hBudget
    change (∑ x ∈ V, (6 - spokes G H x)) + (6 - spokes G H z) ≤ 3 at h
    omega
  have hGradeDef (x : Fin 67) (hx : x ∈ H) :
      bareDegree G x ≤ 9 + (6 - spokes G H x) := by
    exact (hGrade x hx).trans (Nat.le_add_right _ _)
  have haS : a ∈ S := by change a ∈ bareRow G u ∩ H; rw [hOld]; simp
  have hbS : b ∈ S := by change b ∈ bareRow G u ∩ H; rw [hOld]; simp
  have hzS : z ∈ S := by change z ∈ bareRow G u ∩ H; rw [hOld]; simp
  have haH := (mem_inter.mp haS).2
  have hbH := (mem_inter.mp hbS).2
  have hzH := (mem_inter.mp hzS).2
  have hPureA := rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp hGradeDef haH ha9 ha6
  have hPureB := rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp hGradeDef hbH hb9 hb6
  have hDegreeZ := rank_eleven_six_spoke_nine_six_two_pure_old_requires_ordinary_large
    c hH hAlpha hSp hGrade hu hu9 hu6 hOld hab haz hbz ha9 hb9 hPureA hPureB hz8
  have hzNot6 : spokes G H z ≠ 6 := by
    intro hz6
    have hDegreeCap := rank_eleven_six_spoke_eight_six_degree_le_ten
      c hH hAlpha hSp hGrade hzH hz8 hz6
    omega
  have hz5 : spokes G H z = 5 := by
    have hzCap := hSp z hzH
    omega
  have hMates := rank_eleven_six_spoke_eight_five_ordinary_large_two_nine_six_mates
    c hH hAlpha hSp hGrade hzH
    hz8 hz5 hDegreeZ
  have hzu : Bare G z u := by
    have huz : Bare G u z := (mem_filter.mp (mem_inter.mp hzS).1).2
    exact ⟨huz.1.symm, fun ⟨w, hwz, hwu⟩ => huz.2 ⟨w, hwu, hwz⟩⟩
  let M := bareRow G z ∩ H
  let Q := M.filter (fun q => bareDegree G q = 9 ∧ spokes G H q = 6)
  have huQ : u ∈ Q := by
    apply mem_filter.mpr
    refine ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzu⟩, hu⟩, hu9, hu6⟩
  obtain ⟨q, hqQ, hqu⟩ : ∃ q ∈ Q, q ≠ u := by
    by_contra hn
    have hQsub : Q ⊆ {u} := by
      intro q hq
      by_cases heq : q = u
      · simp [heq]
      · exact False.elim (hn ⟨q, hq, heq⟩)
    have hQcard := card_le_card hQsub
    change 2 ≤ Q.card at hMates
    have hQle : Q.card ≤ 1 := by simpa using hQcard
    omega
  obtain ⟨hqM, hq9, hq6⟩ := mem_filter.mp hqQ
  exact ⟨q, hqM, hqu, hq9, hq6⟩

open Classical in
theorem rank_eleven_six_spoke_two_old_p_eight_one_new_p_case
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u a b z p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hOld : bareRow G u ∩ H = {a, b, z}) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (ha9 : bareDegree G a = 9) (ha6 : spokes G H a = 6)
    (hb9 : bareDegree G b = 9) (hb6 : spokes G H b = 6)
    (hz8 : bareDegree G z = 8)
    (hp : p ∈ (J ∩ H) \ (bareRow G u ∩ H))
    (hp6 : spokes G H p = 6)
    (hq : q ∈ (J ∩ H) \ (bareRow G u ∩ H))
    (hqNot6 : spokes G H q ≠ 6) :
    spokes G H z = 4 ∨
      (spokes G H z = 5 ∧
        ∃ w ∈ bareRow G z ∩ H, w ≠ u ∧ bareDegree G w = 9 ∧ spokes G H w = 6) := by
  let S := bareRow G u ∩ H
  let T := J ∩ H
  let V := T \ S
  obtain ⟨hNewGrade, hBudget⟩ := rank_eleven_six_spoke_two_old_p_eight_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep hOld hab haz hbz ha9 ha6 hb9 hb6 hz8
  have hp9 := hNewGrade p hp
  have _hpP : p ∈ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6) := by
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).2, hp9, hp6⟩
  have _hpNeqQ : p ≠ q := by
    intro heq
    subst q
    exact hqNot6 hp6
  have hqH := (mem_inter.mp (mem_sdiff.mp hq).1).2
  have hqSp5 : spokes G H q ≤ 5 := by
    have h := hSp q hqH
    omega
  have hqDef : 1 ≤ 6 - spokes G H q := by omega
  have hzLow : 4 ≤ spokes G H z := by
    have h := hBudget
    change (∑ x ∈ V, (6 - spokes G H x)) + (6 - spokes G H z) ≤ 3 at h
    have hVq : q ∈ V := hq
    have hOne := single_le_sum (s := V) (f := fun x => 6 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hVq
    omega
  have hGradeDef (x : Fin 67) (hx : x ∈ H) :
      bareDegree G x ≤ 9 + (6 - spokes G H x) := by
    exact (hGrade x hx).trans (Nat.le_add_right _ _)
  have haS : a ∈ S := by change a ∈ bareRow G u ∩ H; rw [hOld]; simp
  have hbS : b ∈ S := by change b ∈ bareRow G u ∩ H; rw [hOld]; simp
  have hzS : z ∈ S := by change z ∈ bareRow G u ∩ H; rw [hOld]; simp
  have haH := (mem_inter.mp haS).2
  have hbH := (mem_inter.mp hbS).2
  have hzH := (mem_inter.mp hzS).2
  have hPureA := rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp hGradeDef haH ha9 ha6
  have hPureB := rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp hGradeDef hbH hb9 hb6
  have hDegreeZ := rank_eleven_six_spoke_nine_six_two_pure_old_requires_ordinary_large
    c hH hAlpha hSp hGrade hu hu9 hu6 hOld hab haz hbz ha9 hb9 hPureA hPureB hz8
  have hzNot6 : spokes G H z ≠ 6 := by
    intro hz6
    have hDegreeCap := rank_eleven_six_spoke_eight_six_degree_le_ten
      c hH hAlpha hSp hGrade hzH hz8 hz6
    omega
  have hzCases : spokes G H z = 4 ∨ spokes G H z = 5 := by
    have hzCap := hSp z hzH
    omega
  rcases hzCases with hz4 | hz5
  · exact Or.inl hz4
  · have hMates := rank_eleven_six_spoke_eight_five_ordinary_large_two_nine_six_mates
      c hH hAlpha hSp hGrade hzH hz8 hz5 hDegreeZ
    have hzu : Bare G z u := by
      have huz : Bare G u z := (mem_filter.mp (mem_inter.mp hzS).1).2
      exact ⟨huz.1.symm, fun ⟨w, hwz, hwu⟩ => huz.2 ⟨w, hwu, hwz⟩⟩
    let M := bareRow G z ∩ H
    let Q := M.filter (fun w => bareDegree G w = 9 ∧ spokes G H w = 6)
    have huQ : u ∈ Q := by
      apply mem_filter.mpr
      exact ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzu⟩, hu⟩, hu9, hu6⟩
    have hQexists : ∃ w ∈ Q, w ≠ u := by
      by_contra hn
      have hSub : Q ⊆ {u} := by
        intro w hw
        by_cases heq : w = u
        · simp [heq]
        · exact False.elim (hn ⟨w, hw, heq⟩)
      have hCard := card_le_card hSub
      change 2 ≤ Q.card at hMates
      have hQle : Q.card ≤ 1 := by simpa using hCard
      omega
    obtain ⟨w, hwQ, hwu⟩ := hQexists
    obtain ⟨hwM, hw9, hw6⟩ := mem_filter.mp hwQ
    exact Or.inr ⟨hz5, w, hwM, hwu, hw9, hw6⟩

open Classical in
theorem rank_eleven_six_spoke_two_old_p_two_new_p_count
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u a b z p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hOld : bareRow G u ∩ H = {a, b, z}) (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z)
    (ha9 : bareDegree G a = 9) (ha6 : spokes G H a = 6)
    (hb9 : bareDegree G b = 9) (hb6 : spokes G H b = 6)
    (hz8 : bareDegree G z = 8)
    (hp : p ∈ (J ∩ H) \ (bareRow G u ∩ H))
    (hq : q ∈ (J ∩ H) \ (bareRow G u ∩ H)) (hpq : p ≠ q)
    (hp9 : bareDegree G p = 9) (hp6 : spokes G H p = 6)
    (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6) :
    5 ≤ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card := by
  let S := bareRow G u ∩ H
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  obtain ⟨_, _, hKeep, _, _, _⟩ := rank_eleven_six_spoke_nine_six_step_profile
    c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  have haS : a ∈ S := by change a ∈ bareRow G u ∩ H; rw [hOld]; simp
  have hbS : b ∈ S := by change b ∈ bareRow G u ∩ H; rw [hOld]; simp
  have huNotS : u ∉ S := by
    intro huS
    exact (mem_filter.mp (mem_inter.mp huS).1).2.1.ne rfl
  have hpNotS : p ∉ S := (mem_sdiff.mp hp).2
  have hqNotS : q ∉ S := (mem_sdiff.mp hq).2
  have huNotJ : u ∉ J := by
    intro huJ
    have haJ : a ∈ J := hKeep haS
    have hBare : Bare G u a := (mem_filter.mp (mem_inter.mp haS).1).2
    have hua : u ≠ a := by
      intro heq
      apply huNotS
      simpa [heq] using haS
    exact hJ huJ haJ hua hBare.1
  have hpJ : p ∈ J := (mem_inter.mp (mem_sdiff.mp hp).1).1
  have hqJ : q ∈ J := (mem_inter.mp (mem_sdiff.mp hq).1).1
  have hUp : u ≠ p := by intro heq; subst p; exact huNotJ hpJ
  have hUq : u ≠ q := by intro heq; subst q; exact huNotJ hqJ
  have haU : a ≠ u := by intro heq; apply huNotS; simpa [heq] using haS
  have hbU : b ≠ u := by intro heq; apply huNotS; simpa [heq] using hbS
  have haP : a ≠ p := by intro heq; apply hpNotS; simpa [heq] using haS
  have hbP : b ≠ p := by intro heq; apply hpNotS; simpa [heq] using hbS
  have haQ : a ≠ q := by intro heq; apply hqNotS; simpa [heq] using haS
  have hbQ : b ≠ q := by intro heq; apply hqNotS; simpa [heq] using hbS
  have hAP : p ∈ P := mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hp).1).2, hp9, hp6⟩
  have hAQ : q ∈ P := mem_filter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hq).1).2, hq9, hq6⟩
  have hAU : u ∈ P := mem_filter.mpr ⟨hu, hu9, hu6⟩
  have hAA : a ∈ P := mem_filter.mpr ⟨(mem_inter.mp haS).2, ha9, ha6⟩
  have hBB : b ∈ P := mem_filter.mpr ⟨(mem_inter.mp hbS).2, hb9, hb6⟩
  have hSub : ({u, a, b, p, q} : Finset (Fin 67)) ⊆ P := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hAU
    · exact hAA
    · exact hBB
    · exact hAP
    · exact hAQ
  have hPqCard : ({p, q} : Finset (Fin 67)).card = 2 := card_pair hpq
  have hABpqCard : ({a, b, p, q} : Finset (Fin 67)).card = 4 := by
    change (insert a (insert b ({p, q} : Finset (Fin 67)))).card = 4
    rw [card_insert_of_notMem (by simp [hab, haP, haQ]),
      card_insert_of_notMem (by simp [hbP, hbQ]), hPqCard]
  have hUNotABpq : u ∉ ({a, b, p, q} : Finset (Fin 67)) := by
    simp [haU.symm, hbU.symm, hUp, hUq]
  have hCard : ({u, a, b, p, q} : Finset (Fin 67)).card = 5 := by
    change (insert u ({a, b, p, q} : Finset (Fin 67))).card = 5
    rw [card_insert_of_notMem hUNotABpq, hABpqCard]
  exact hCard ▸ card_le_card hSub

#print axioms rank_eleven_six_spoke_two_old_p_eight_profile
#print axioms rank_eleven_six_spoke_two_old_p_eight_profile_external_mate
#print axioms rank_eleven_six_spoke_two_old_p_eight_one_new_p_case
#print axioms rank_eleven_six_spoke_two_old_p_two_new_p_count
end Erdos151.Order67
