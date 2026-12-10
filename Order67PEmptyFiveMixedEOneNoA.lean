import Order67PEmptyFiveMixedEOneArithmetic

/-! Exact no-A profile and off-root excess at an e=1 leaf terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)
open ManyHigh (bare_row_cut)
open Classical

/-- If no (10,7) hub exists, every e=1 mixed-leaf terminal selects one
(10,6) and two (9,7) centers. Its one unit of marked slack is exhausted, and
every outside vertex other than the root has at most two bare contacts to J. -/
theorem noP_five_mixed_one_exceptional_noA_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p)
    (hExceptional : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareDegree G y = 8)).card = 1)
    (hNoA : ∀ a ∈ H, ¬ (bareDegree G a = 10 ∧ spokes G H a = 7))
    {u p : Fin 67} (hu : u ∈ H.filter (fun y => spokes G H y = 8))
    (hp : p ∈ H \ (H.filter (fun y => spokes G H y = 8))) (hEdge : Bare G u p) :
    ∃ (J : Finset (Fin 67)) (d : Fin 67),
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧
      (J ∩ (H.filter fun y => spokes G H y = 8)).card = 4 ∧
      d ∈ (J ∩ H) \ (J ∩ (H.filter fun y => spokes G H y = 8)) ∧
      bareDegree G d = 10 ∧ spokes G H d = 6 ∧
      (∀ x ∈ (J ∩ H) \ (J ∩ (H.filter fun y => spokes G H y = 8)), x ≠ d →
        bareDegree G x = 9 ∧ spokes G H x = 7) ∧
      bareContacts G (J \ H) u = 5 ∧
      (∀ y ∉ J, y ≠ u → bareContacts G J y ≤ 2) := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4,
      hBudget, hProfile⟩ :=
    noP_five_mixed_terminal_selected_X_sum hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_filter.mp hu).1 (mem_filter.mp hu).2 (mem_sdiff.mp hp).1
      (by intro hp8; exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hp8⟩)) hEdge
  let K := J ∩ U
  let S := J ∩ H
  let Y := S \ K
  let E := K.filter fun y => bareContacts G H y = 0
  rcases hProfile with ⟨hLower, hEbound⟩
  have hUcard : U.card = 5 := by simpa [U] using hCount
  have hKcard : K.card = 4 := by simpa [K, U] using hK4
  have hOmitted : (U \ J).card = 1 := by
    have hPart := card_sdiff_add_card_inter U J
    have hInter : U ∩ J = K := by ext x; simp [K, and_comm]
    rw [hInter, hUcard, hKcard] at hPart
    omega
  have huMiss : u ∈ U \ J := mem_sdiff.mpr ⟨hu, huNotJ⟩
  have hUGrade (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 9 := by
    exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hContactLe (x : Fin 67) (hx : x ∈ U) : bareContacts G H x ≤ 1 :=
    noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hContactGrade (x : Fin 67) (hx : x ∈ U) :
      bareDegree G x = 8 + bareContacts G H x := by
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hCut2 := (bare_row_cut (G := G) (H := H) x).2
    change (ManyHigh.bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
    change (ManyHigh.bareRow G x ∩ H).card = bareContacts G H x at hCut2
    rw [hCut2, (mem_filter.mp hx).2] at hCut
    omega
  have huContactPos : 0 < bareContacts G H u := by
    have hpBare : p ∈ H.filter (Bare G u) :=
      mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hEdge⟩
    have hpos : 0 < (H.filter (Bare G u)).card := card_pos.mpr ⟨p, hpBare⟩
    simpa [bareContacts] using hpos
  have huGrade9 : bareDegree G u = 9 := by
    have hc := hContactGrade u hu
    have hle := hContactLe u hu
    omega
  have hz : ∃ z ∈ U, bareDegree G z = 8 := by
    obtain ⟨z, hz⟩ := card_eq_one.mp (by simpa [U] using hExceptional)
    have hmem : z ∈ ({z} : Finset (Fin 67)) := by simp
    rw [← hz] at hmem
    have hzE : z ∈ U.filter (fun y => bareDegree G y = 8) := by simpa [U] using hmem
    exact ⟨z, (mem_filter.mp hzE).1, (mem_filter.mp hzE).2⟩
  obtain ⟨z, hzU, hz8⟩ := hz
  have huz : u ≠ z := by intro h; subst z; omega
  have hzMiss : z ∈ J := by
    by_contra hzJ
    have hzOut : z ∈ U \ J := mem_sdiff.mpr ⟨hzU, hzJ⟩
    have hPair : ({u, z} : Finset (Fin 67)) ⊆ U \ J := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huMiss
      · exact hzOut
    have hPairCard : ({u,z} : Finset (Fin 67)).card = 2 := by
      rw [card_pair huz]
    have hLe := card_le_card hPair
    rw [hPairCard, hOmitted] at hLe
    omega
  have hzK : z ∈ K := mem_inter.mpr ⟨hzMiss, hzU⟩
  have hzBareContact : bareContacts G H z = 0 := by
    have hc := hContactGrade z hzU
    have hle := hContactLe z hzU
    omega
  have hEpos : 0 < E.card := card_pos.mpr ⟨z, mem_filter.mpr ⟨hzK, hzBareContact⟩⟩
  have hYcard : Y.card = 3 := by
    have hSub : K ⊆ S := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hPart := card_sdiff_add_card_inter S K
    have hScard : S.card = 7 := by simpa [S] using hWidth
    rw [inter_eq_right.mpr hSub, hScard, hKcard] at hPart
    change (S \ K).card + 4 = 7 at hPart
    change (S \ K).card = 3
    omega
  have hGrade (x : Fin 67) (hx : x ∈ Y) : bareDegree G x ≤ 10 := by
    have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
    exact noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
  have hYlower : 28 ≤ ∑ x ∈ Y, bareDegree G x := by
    have hEeq : E = (J ∩ U).filter (fun y => bareContacts G H y = 0) := by simp [E, K]
    have hLower' : 27 + E.card ≤ ∑ x ∈ Y, bareDegree G x := by
      change 27 + ((J ∩ U).filter (fun y => bareContacts G H y = 0)).card ≤
        ∑ x ∈ (J ∩ H) \ (J ∩ U), bareDegree G x at hLower
      simpa [E, Y, S, K] using hLower
    omega
  have hSpokeBudget : (∑ x ∈ S, (7 - spokes G H x)) ≤ 1 := by
    have hB : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
          (∑ y ∈ (H \ J).erase u,
            (2 - bareContacts G (J ∩ H) y - if y ∈ U then 1 else 0)) ≤ 1 := by
      simpa [U] using hBudget
    change (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1
    calc
      _ ≤ (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u := Nat.le_add_right _ _
      _ ≤ (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
          (∑ y ∈ (H \ J).erase u,
            (2 - bareContacts G (J ∩ H) y - if y ∈ U then 1 else 0)) := Nat.le_add_right _ _
      _ ≤ 1 := hB
  let A := Y.filter fun x => bareDegree G x = 10
  have hAcard : A.card ≥ 1 := by
    by_contra hNo
    have hAll9 (x : Fin 67) (hx : x ∈ Y) : bareDegree G x ≤ 9 := by
      by_contra! h
      have h10bound := hGrade x hx
      have h10 : bareDegree G x = 10 := by omega
      have hxA : x ∈ A := mem_filter.mpr ⟨hx, h10⟩
      have : 0 < A.card := card_pos.mpr ⟨x, hxA⟩
      omega
    have hs := sum_le_sum (s := Y) hAll9
    rw [sum_const, smul_eq_mul, hYcard] at hs
    omega
  have hAcardLe : A.card ≤ 1 := by
    have hEach (x : Fin 67) (hx : x ∈ A) : (1 : ℕ) ≤ 7 - spokes G H x := by
      have hNoA' := hNoA x ((mem_inter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2)
      have h7ne : spokes G H x ≠ 7 := by
        intro h7
        exact hNoA' ⟨(mem_filter.mp hx).2,h7⟩
      have hxH := (mem_inter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
      have hLe := hSpokes x hxH
      have hxNot8 : spokes G H x ≠ 8 := by
        intro h8
        exact (mem_sdiff.mp (mem_filter.mp hx).1).2
          (mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).1,
            mem_filter.mpr ⟨hxH,h8⟩⟩)
      omega
    calc
      A.card = ∑ x ∈ A, (1 : ℕ) := by simp
      _ ≤ ∑ x ∈ A, (7 - spokes G H x) := sum_le_sum hEach
      _ ≤ ∑ x ∈ S, (7 - spokes G H x) := by
        have hASub : A ⊆ S := by
          intro x hx
          exact (mem_sdiff.mp (mem_filter.mp hx).1).1
        exact sum_le_sum_of_subset_of_nonneg hASub (fun _ _ _ => Nat.zero_le _)
      _ ≤ 1 := hSpokeBudget
  have hAone : A.card = 1 := by omega
  obtain ⟨d, hd⟩ := card_eq_one.mp hAone
  have hdA : d ∈ A := by rw [hd]; simp
  have hdY := (mem_filter.mp hdA).1
  have hd10 := (mem_filter.mp hdA).2
  have hd6 : spokes G H d = 6 := by
    have hdS : d ∈ S := (mem_sdiff.mp hdY).1
    have hDef := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hdS
    have hNoA' := hNoA d ((mem_inter.mp hdS).2)
    have hNe7 : spokes G H d ≠ 7 := by
      intro h7
      exact hNoA' ⟨hd10,h7⟩
    have hNot8 : spokes G H d ≠ 8 := by
      intro h8
      exact (mem_sdiff.mp hdY).2 (mem_inter.mpr ⟨(mem_inter.mp hdS).1,
        mem_filter.mpr ⟨(mem_inter.mp hdS).2,h8⟩⟩)
    have hLe := hSpokes d (mem_inter.mp hdS).2
    omega
  have hOtherGrade (x : Fin 67) (hxY : x ∈ Y) (hxd : x ≠ d) : bareDegree G x = 9 := by
    let R := Y.erase d
    have hRestCard : R.card = 2 := by simp [R, hdY, hYcard]
    have hRestGrade (y : Fin 67) (hy : y ∈ R) : bareDegree G y ≤ 9 := by
      have hyY := (mem_erase.mp (by simpa [R] using hy)).2
      have hy10 : bareDegree G y ≠ 10 := by
        intro h10
        have hyA : y ∈ A := mem_filter.mpr ⟨hyY,h10⟩
        have hySingleton : y ∈ ({d} : Finset (Fin 67)) := by rw [← hd]; exact hyA
        exact (mem_erase.mp (by simpa [R] using hy)).1 (Finset.mem_singleton.mp hySingleton)
      have hh := hGrade y hyY
      omega
    have hRestEq : (∑ y ∈ R, bareDegree G y) = 18 := by
      have hSplit := sum_sdiff (f := bareDegree G)
        (show ({d} : Finset (Fin 67)) ⊆ Y from singleton_subset_iff.mpr hdY)
      have hErase : Y.erase d = Y \ {d} := by ext y; simp [and_comm]
      rw [← hErase] at hSplit
      have hSplit' : (∑ y ∈ R, bareDegree G y) + bareDegree G d =
          ∑ y ∈ Y, bareDegree G y := by simpa [R, hdY] using hSplit
      have hRestLe := sum_le_sum (s := R) hRestGrade
      rw [sum_const, smul_eq_mul, hRestCard] at hRestLe
      have hRestGe : 18 ≤ (∑ y ∈ R, bareDegree G y) := by
        have hh := hYlower
        omega
      omega
    have hxR : x ∈ R := mem_erase.mpr ⟨hxd,hxY⟩
    have hSplitR := sum_sdiff (f := bareDegree G)
      (show ({x} : Finset (Fin 67)) ⊆ R from singleton_subset_iff.mpr hxR)
    have hEraseR : R.erase x = R \ {x} := by ext y; simp [and_comm]
    rw [← hEraseR] at hSplitR
    have hSplitR' : (∑ y ∈ R.erase x, bareDegree G y) + bareDegree G x =
        ∑ y ∈ R, bareDegree G y := by simpa [hxR] using hSplitR
    have hOneCard : (R.erase x).card = 1 := by rw [card_erase_of_mem hxR,hRestCard]
    have hOtherLe : (∑ y ∈ R.erase x, bareDegree G y) ≤ 9 := by
      have hs := sum_le_sum (s := R.erase x) (fun y hy => hRestGrade y ((mem_erase.mp hy).2))
      rw [sum_const,smul_eq_mul,hOneCard] at hs
      exact hs
    have hxLe := hRestGrade x hxR
    omega
  have hOtherSpoke (x : Fin 67) (hxY : x ∈ Y) (hxd : x ≠ d) : spokes G H x = 7 := by
    have hxS : x ∈ S := (mem_sdiff.mp hxY).1
    have hPair : ({d,x} : Finset (Fin 67)) ⊆ S := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (mem_sdiff.mp hdY).1
      · exact hxS
    have hPairSum : (∑ y ∈ ({d,x} : Finset (Fin 67)), (7 - spokes G H y)) =
        (7 - spokes G H d) + (7 - spokes G H x) := by
      rw [show ({d,x} : Finset (Fin 67)) = insert d {x} by ext y; simp [or_comm]]
      rw [sum_insert (by simpa using Ne.symm hxd)]
      simp
    have hSubSum := sum_le_sum_of_subset_of_nonneg
      (f := fun y => 7 - spokes G H y) hPair (fun _ _ _ => Nat.zero_le _)
    rw [hPairSum,hd6] at hSubSum
    have hDelta := hSubSum.trans hSpokeBudget
    have hSpokeUpper := hSpokes x (mem_inter.mp hxS).2
    have hxNotU : x ∉ U := by
      intro hxU
      exact (mem_sdiff.mp hxY).2 (mem_inter.mpr ⟨(mem_inter.mp hxS).1, hxU⟩)
    have hxNot8 : spokes G H x ≠ 8 := by
      intro h8
      exact hxNotU (mem_filter.mpr ⟨(mem_inter.mp hxS).2, h8⟩)
    omega
  have hNoOffroot : ∀ y ∉ J, y ≠ u → bareContacts G J y ≤ 2 := by
    intro y hyJ hyu
    by_contra! hLarge
    have hyO : y ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ y,hyJ⟩
    have huO : u ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ u,huNotJ⟩
    have huy : u ≠ y := Ne.symm hyu
    have hPair : ({u,y} : Finset (Fin 67)) ⊆ univ \ J := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huO
      · exact hyO
    have hRootContacts : 6 ≤ bareContacts G J u := by
      let R := (J \ H).filter (Bare G u)
      have hRcard : R.card = 5 := by simpa [R, bareContacts] using hRet
      have hpBare : p ∈ J.filter (Bare G u) := mem_filter.mpr ⟨hpJ,hEdge⟩
      have hpNotR : p ∉ R := by intro hpR; exact (mem_sdiff.mp (mem_filter.mp hpR).1).2 (mem_sdiff.mp hp).1
      have hSub : insert p R ⊆ J.filter (Bare G u) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxR
        · exact hpBare
        · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hxR).1).1,(mem_filter.mp hxR).2⟩
      have hIns : (insert p R).card = 6 := by rw [card_insert_of_notMem hpNotR,hRcard]
      have hLe := card_le_card hSub
      change (insert p R).card ≤ bareContacts G J u at hLe
      omega
    have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huNotJ
    simp only [sdiff_empty] at hCenter
    change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hCenter
    have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hJ12
    have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 88 := by
      have hLowSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 25 := by
        have hPart := card_sdiff_add_card_inter J H
        change (J \ H).card + (J ∩ H).card = J.card at hPart
        rw [hWidth,hJ12] at hPart
        have hs := sum_le_sum (s := J \ H)
          (fun x hx => hLow x (mem_sdiff.mp hx).2)
        rw [sum_const,smul_eq_mul] at hs
        omega
      have hUK : (∑ x ∈ K, bareDegree G x) ≤ 35 := by
        let B := K.filter fun x => bareDegree G x = 8
        have hzB : z ∈ B := mem_filter.mpr ⟨hzK,hz8⟩
        have hBcard : 1 ≤ B.card := card_pos.mpr ⟨z,hzB⟩
        have hEach (x : Fin 67) (hx : x ∈ K) :
            bareDegree G x + (if bareDegree G x = 8 then 1 else 0) ≤ 9 := by
          have hg := hUGrade x (mem_inter.mp hx).2
          by_cases h8 : bareDegree G x = 8 <;> simp [h8] <;> omega
        have hsum := sum_le_sum hEach
        have hInd : (∑ x ∈ K, (if bareDegree G x = 8 then 1 else 0)) = B.card := by
          rw [← sum_filter]
          simp [B]
        rw [sum_add_distrib,hInd,sum_const,smul_eq_mul] at hsum
        rw [hKcard] at hsum
        omega
      have hYsum : (∑ x ∈ Y, bareDegree G x) = 28 := by
        exact eOne_three_term_sum Y d (bareDegree G) hYcard hdY hd10 hOtherGrade
      have hSplit1 := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
      rw [sdiff_inter_self_left] at hSplit1
      have hSplit2 := sum_sdiff (f := bareDegree G) (show K ⊆ S from by
        intro x hx
        exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩)
      have hHighSplit : (∑ x ∈ Y, bareDegree G x) + (∑ x ∈ K, bareDegree G x) =
          (∑ x ∈ S, bareDegree G x) := by simpa [Y] using hSplit2
      have hLowSplit : (∑ x ∈ J \ H, bareDegree G x) +
          (∑ x ∈ S, bareDegree G x) = (∑ x ∈ J, bareDegree G x) := by
        simpa [S, sdiff_inter_self_left, add_comm] using hSplit1
      omega
    have hRawLower : 88 ≤ ∑ x ∈ J, bareDegree G x := by omega
    have hRawEq : (∑ x ∈ J, bareDegree G x) = 88 := by omega
    have hRootEq : bareContacts G J u = 6 := by omega
    have hEffEq : effective G J = 84 := by omega
    have hTotalExcess : (∑ y ∈ univ \ J, (bareContacts G J y - 2)) = 4 := by
      have hIdentity := bareDegree_sum_eq_effective_add_excess (G := G) hJ
      change (∑ x ∈ J, bareDegree G x) = effective G J +
        (∑ y ∈ univ \ J, (bareContacts G J y - 2)) at hIdentity
      rw [hRawEq,hEffEq] at hIdentity
      omega
    have huTerm : bareContacts G J u - 2 = 4 := by rw [hRootEq]
    have hyTerm : 1 ≤ bareContacts G J y - 2 := by omega
    have hPairSub : ({u,y} : Finset (Fin 67)) ⊆ univ \ J := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huO
      · exact hyO
    have hPairSum : (∑ x ∈ ({u,y} : Finset (Fin 67)), (bareContacts G J x - 2)) =
        (bareContacts G J u - 2) + (bareContacts G J y - 2) := by
      simp [huy]
    have hSubSum := sum_le_sum_of_subset_of_nonneg
      (f := fun x => bareContacts G J x - 2) hPairSub (fun _ _ _ => Nat.zero_le _)
    rw [hPairSum] at hSubSum
    omega
  refine ⟨J, d, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hK4, hdY, hd10, hd6, ?_, hRet, hNoOffroot⟩
  intro x hx hxd
  have hxY : x ∈ Y := by simpa [Y, S, K, U] using hx
  exact ⟨hOtherGrade x hxY hxd, hOtherSpoke x hxY hxd⟩

#print axioms noP_five_mixed_one_exceptional_noA_terminal
end Erdos151.Order67.ThirteenHighThirteen
