import Order67ThirteenHighElevenZeroACount
import Order67ThirteenHighElevenZeroSixSpokeNineSixTwoMore

/-! The last two non-seven-spoke highs in the eleven-A all-grade-nine branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_all_grade_nine_eleven_seven_spoke_exception_geometry
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hACard : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card = 11) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ bareDegree G x = 9 ∧ bareDegree G y = 9 ∧
      spokes G H x ≤ 6 ∧ spokes G H y ≤ 6 ∧
      2 ≤ bareContacts G (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) x ∧
      2 ≤ bareContacts G (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) y := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := H \ A
  have hASub : A ⊆ H := filter_subset _ _
  have hBCard : B.card = 2 := by
    have h := card_sdiff_add_card_eq_card hASub
    change (H \ A).card + A.card = H.card at h
    rw [hH, hACard] at h
    dsimp [B]
    omega
  obtain ⟨x,y,hxy,hB⟩ := card_eq_two.mp hBCard
  have hxB : x ∈ B := hB.symm ▸ mem_insert_self _ _
  have hyB : y ∈ B := hB.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hxH : x ∈ H := (mem_sdiff.mp hxB).1
  have hyH : y ∈ H := (mem_sdiff.mp hyB).1
  have hxA : x ∉ A := (mem_sdiff.mp hxB).2
  have hyA : y ∉ A := (mem_sdiff.mp hyB).2
  have hx9 := hGrade x hxH
  have hy9 := hGrade y hyH
  have hx7 : spokes G H x ≠ 7 := by
    intro h
    exact hxA (mem_filter.mpr ⟨hxH,hx9,h⟩)
  have hy7 : spokes G H y ≠ 7 := by
    intro h
    exact hyA (mem_filter.mpr ⟨hyH,hy9,h⟩)
  have hx8 : spokes G H x ≠ 8 := by
    intro h
    have hxU : x ∈ isolates G H := mem_filter.mpr ⟨hxH,h⟩
    rw [card_eq_zero.mp hZero] at hxU
    exact notMem_empty _ hxU
  have hy8 : spokes G H y ≠ 8 := by
    intro h
    have hyU : y ∈ isolates G H := mem_filter.mpr ⟨hyH,h⟩
    rw [card_eq_zero.mp hZero] at hyU
    exact notMem_empty _ hyU
  have hxCap := c.spokesCap x hxH
  have hyCap := c.spokesCap y hyH
  have hxCut := (bare_row_cut (G := G) (H := H) x).1
  have hyCut := (bare_row_cut (G := G) (H := H) y).1
  have hxContacts : bareContacts G H x = 9 - spokes G H x := by
    have he := (bare_row_cut (G := G) (H := H) x).2
    change (bareRow G x ∩ H).card = bareContacts G H x at he
    rw [he] at hxCut
    omega
  have hyContacts : bareContacts G H y = 9 - spokes G H y := by
    have he := (bare_row_cut (G := G) (H := H) y).2
    change (bareRow G y ∩ H).card = bareContacts G H y at he
    rw [he] at hyCut
    omega
  have hxTotal : 3 ≤ bareContacts G H x := by rw [hxContacts]; omega
  have hyTotal : 3 ≤ bareContacts G H y := by rw [hyContacts]; omega
  have hxInsideB : bareContacts G B x ≤ 1 := by
    have hSub : B.filter (Bare G x) ⊆ B.erase x := by
      intro z hz
      obtain ⟨hzB,hxz⟩ := mem_filter.mp hz
      have hzx : z ≠ x := by
        intro he
        exact hxz.1.ne he.symm
      exact mem_erase.mpr ⟨hzx,hzB⟩
    have hErase : (B.erase x).card = 1 := by
      rw [card_erase_of_mem hxB,hBCard]
    change (B.filter (Bare G x)).card ≤ 1
    exact (card_le_card hSub).trans_eq hErase
  have hyInsideB : bareContacts G B y ≤ 1 := by
    have hSub : B.filter (Bare G y) ⊆ B.erase y := by
      intro z hz
      obtain ⟨hzB,hyz⟩ := mem_filter.mp hz
      have hzy : z ≠ y := by
        intro he
        exact hyz.1.ne he.symm
      exact mem_erase.mpr ⟨hzy,hzB⟩
    have hErase : (B.erase y).card = 1 := by
      rw [card_erase_of_mem hyB,hBCard]
    change (B.filter (Bare G y)).card ≤ 1
    exact (card_le_card hSub).trans_eq hErase
  have hxPartition := bareContacts_partition (G := G) (I := H) (H := A) x
  have hyPartition := bareContacts_partition (G := G) (I := H) (H := A) y
  have hxBDef : H \ A = B := rfl
  have hxADef : H ∩ A = A := by simp [A]
  rw [hxBDef,hxADef] at hxPartition hyPartition
  have hxAcross : 2 ≤ bareContacts G A x := by omega
  have hyAcross : 2 ≤ bareContacts G A y := by omega
  exact ⟨x,hxH,y,hyH,hxy,hx9,hy9,by omega,by omega,hxAcross,hyAcross⟩

#print axioms rank_eleven_all_grade_nine_eleven_seven_spoke_exception_geometry

open Classical in
theorem rank_eleven_all_grade_nine_eleven_seven_spoke_exception_contact_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hACard : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)).card = 11)
    {x y : Fin 67} (hxy : x ≠ y) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx9 : bareDegree G x = 9) (hy9 : bareDegree G y = 9)
    (hx6 : spokes G H x = 6) (hy6 : spokes G H y = 6)
    (hxA : x ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hyA : y ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) :
    let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
    (Bare G x y → bareContacts G A x = 2 ∧ bareContacts G A y = 2) ∧
      (¬ Bare G x y → bareContacts G A x = 3 ∧ bareContacts G A y = 3) := by
  dsimp
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := H \ A
  have hASub : A ⊆ H := filter_subset _ _
  have hBCard : B.card = 2 := by
    have h := card_sdiff_add_card_eq_card hASub
    change (H \ A).card + A.card = H.card at h
    rw [hH, hACard] at h
    dsimp [B]
    omega
  have hxB : x ∈ B := mem_sdiff.mpr ⟨hxH,hxA⟩
  have hyB : y ∈ B := mem_sdiff.mpr ⟨hyH,hyA⟩
  have hBPair : B = {x,y} := by
    apply eq_of_subset_of_card_le
    · intro z hz
      have hzxy : z = x ∨ z = y := by
        by_contra hn
        have hzNotx : z ≠ x := by intro he; exact hn (Or.inl he)
        have hzNoty : z ≠ y := by intro he; exact hn (Or.inr he)
        have hSub : insert x (insert y {z}) ⊆ B := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact hxB
          · exact hyB
          · exact hz
        have hc : 3 ≤ B.card := by
          have hcard : (insert x (insert y ({z} : Finset (Fin 67)))).card = 3 := by
            have hyNotZ : y ∉ ({z} : Finset (Fin 67)) := by
              simp only [mem_singleton]
              exact hzNoty.symm
            have hxNotYZ : x ∉ insert y ({z} : Finset (Fin 67)) := by
              simp only [mem_insert, mem_singleton]
              intro hx
              rcases hx with h | h
              · exact hxy h
              · exact hzNotx h.symm
            rw [Finset.card_insert_of_notMem hxNotYZ,
              Finset.card_insert_of_notMem hyNotZ]
            simp
          calc
            3 = (insert x (insert y ({z} : Finset (Fin 67)))).card := hcard.symm
            _ ≤ B.card := card_le_card hSub
        omega
      rcases hzxy with rfl | rfl
      · simp
      · simp
    · rw [hBCard]
      simp [hxy]
  have hSplitX := bareContacts_partition (G := G) (I := H) (H := A) x
  have hSplitY := bareContacts_partition (G := G) (I := H) (H := A) y
  rw [show H \ A = B from rfl,show H ∩ A = A from by simp [A]] at hSplitX hSplitY
  have hxx : ¬ Bare G x x := fun h => G.irrefl h.1
  have hyy : ¬ Bare G y y := fun h => G.irrefl h.1
  have hInsideX : bareContacts G B x = if Bare G x y then 1 else 0 := by
    change (B.filter (Bare G x)).card = _
    rw [hBPair]
    by_cases hxyB : Bare G x y <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hxyB, hxx]
  have hSym : Bare G y x ↔ Bare G x y := by
    constructor
    · intro h
      exact ⟨h.1.symm,fun ⟨z,hzx,hzy⟩ => h.2 ⟨z,hzy,hzx⟩⟩
    · intro h
      exact ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩
  have hInsideY : bareContacts G B y = if Bare G x y then 1 else 0 := by
    change (B.filter (Bare G y)).card = _
    rw [hBPair]
    have hyxEq : Bare G y x = Bare G x y := propext hSym
    by_cases hxyB : Bare G x y <;>
      simp [Finset.filter_insert, Finset.filter_singleton, hxyB, hyy, hyxEq]
  have hTotalX : bareContacts G H x = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) x).1
    have he := (bare_row_cut (G := G) (H := H) x).2
    change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hc
    change (bareRow G x ∩ H).card = bareContacts G H x at he
    omega
  have hTotalY : bareContacts G H y = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) y).1
    have he := (bare_row_cut (G := G) (H := H) y).2
    change (bareRow G y ∩ H).card + spokes G H y = bareDegree G y at hc
    change (bareRow G y ∩ H).card = bareContacts G H y at he
    omega
  constructor
  · intro hxyB
    have hx := hSplitX
    have hy := hSplitY
    rw [hInsideX,hTotalX] at hx
    rw [hInsideY,hTotalY] at hy
    simp [hxyB] at hx hy
    have hxA : bareContacts G A x = 2 := by omega
    have hyA : bareContacts G A y = 2 := by omega
    simpa [A] using And.intro hxA hyA
  · intro hxyB
    have hx := hSplitX
    have hy := hSplitY
    rw [hInsideX,hTotalX] at hx
    rw [hInsideY,hTotalY] at hy
    simp [hxyB] at hx hy
    have hxA : bareContacts G A x = 3 := by omega
    have hyA : bareContacts G A y = 3 := by omega
    simpa [A] using And.intro hxA hyA

#print axioms rank_eleven_all_grade_nine_eleven_seven_spoke_exception_contact_profile

/-- With two six-spoke exceptions, the induced bare-incidence sum inside the
eleven seven-spoke highs is pinned down by whether the exceptions meet. -/
theorem rank_eleven_all_grade_nine_eleven_seven_spoke_internal_incidence
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hGrade : ∀ z ∈ H, bareDegree G z = 9)
    (hACard : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 11)
    {x y : Fin 67} (hxy : x ≠ y) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx9 : bareDegree G x = 9) (hy9 : bareDegree G y = 9)
    (hx6 : spokes G H x = 6) (hy6 : spokes G H y = 6)
    (hxA : x ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hyA : y ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) :
    let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
    (Bare G x y → (∑ z ∈ A, bareContacts G A z) = 18) ∧
      (¬ Bare G x y → (∑ z ∈ A, bareContacts G A z) = 16) := by
  classical
  dsimp
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := H \ A
  have hASub : A ⊆ H := filter_subset _ _
  have hBCard : B.card = 2 := by
    have h := card_sdiff_add_card_eq_card hASub
    change (H \ A).card + A.card = H.card at h
    rw [hH, hACard] at h
    dsimp [B]
    omega
  have hxB : x ∈ B := mem_sdiff.mpr ⟨hxH,hxA⟩
  have hyB : y ∈ B := mem_sdiff.mpr ⟨hyH,hyA⟩
  have hBPair : B = {x,y} := by
    apply eq_of_subset_of_card_le
    · intro z hz
      by_contra hn
      have hn' : ¬ (z = x ∨ z = y) := by simpa using hn
      have hzNotx : z ≠ x := by intro he; exact hn' (Or.inl he)
      have hzNoty : z ≠ y := by intro he; exact hn' (Or.inr he)
      have hSub : insert x (insert y ({z} : Finset (Fin 67))) ⊆ B := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact hxB
        · exact hyB
        · exact hz
      have hc : 3 ≤ B.card := by
        have hyNotZ : y ∉ ({z} : Finset (Fin 67)) := by
          simp only [mem_singleton]
          exact hzNoty.symm
        have hxNotYZ : x ∉ insert y ({z} : Finset (Fin 67)) := by
          simp only [mem_insert, mem_singleton]
          intro h
          rcases h with h | h
          · exact hxy h
          · exact hzNotx h.symm
        have hcard : (insert x (insert y ({z} : Finset (Fin 67)))).card = 3 := by
          rw [Finset.card_insert_of_notMem hxNotYZ,
            Finset.card_insert_of_notMem hyNotZ]
          simp
        calc
          3 = (insert x (insert y ({z} : Finset (Fin 67)))).card := hcard.symm
          _ ≤ B.card := card_le_card hSub
      omega
    · rw [hBCard]
      simp [hxy]
  have hProfile := rank_eleven_all_grade_nine_eleven_seven_spoke_exception_contact_profile
    c hH hAlpha hZero hGrade hACard hxy hxH hyH hx9 hy9 hx6 hy6 hxA hyA
  have hRowA (z : Fin 67) (hz : z ∈ A) : bareContacts G H z = 2 := by
    have hzH := (mem_filter.mp hz).1
    have hz9 := (mem_filter.mp hz).2.1
    have hz7 := (mem_filter.mp hz).2.2
    have hc := (bare_row_cut (G := G) (H := H) z).1
    have he := (bare_row_cut (G := G) (H := H) z).2
    change (bareRow G z ∩ H).card + spokes G H z = bareDegree G z at hc
    change (bareRow G z ∩ H).card = bareContacts G H z at he
    rw [hz9,hz7] at hc
    omega
  have hTotal : (∑ z ∈ A, bareContacts G H z) = 22 := by
    calc
      _ = ∑ _z ∈ A, (2 : ℕ) := sum_congr rfl (fun z hz => hRowA z hz)
      _ = _ := by simp [hACard, A]
  have hSplit : (∑ z ∈ A, bareContacts G B z) +
      (∑ z ∈ A, bareContacts G A z) = 22 := by
    calc
      _ = ∑ z ∈ A, bareContacts G H z := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro z hz
        have h := bareContacts_partition (G := G) (I := H) (H := A) z
        rw [show H \ A = B from rfl, show H ∩ A = A from by simp [A]] at h
        exact h
      _ = 22 := hTotal
  have hCrossComm := sum_bareContacts_comm (G := G) B A
  have hCross : (∑ z ∈ A, bareContacts G B z) =
      bareContacts G A x + bareContacts G A y := by
    have hPairSum : (∑ z ∈ B, bareContacts G A z) =
        bareContacts G A x + bareContacts G A y := by
      rw [hBPair]
      simp [hxy]
    rw [hPairSum] at hCrossComm
    exact hCrossComm.symm
  constructor
  · intro hxyB
    have hxC := hProfile.1 hxyB
    have hyC := (hProfile.1 hxyB).2
    have hsum : (∑ z ∈ A, bareContacts G B z) = 4 := by
      rw [hCross, hxC.1, hyC]
    have hInternal : (∑ z ∈ A, bareContacts G A z) = 18 := by omega
    simpa [A] using hInternal
  · intro hxyB
    have hxC := hProfile.2 hxyB
    have hyC := (hProfile.2 hxyB).2
    have hsum : (∑ z ∈ A, bareContacts G B z) = 6 := by
      rw [hCross, hxC.1, hyC]
    have hInternal : (∑ z ∈ A, bareContacts G A z) = 16 := by omega
    simpa [A] using hInternal

#print axioms rank_eleven_all_grade_nine_eleven_seven_spoke_internal_incidence

/-- A six-spoke exception row either reaches a local ten-set of width five, or its
next maximum independent successor has width six or seven. -/
theorem rank_eleven_all_grade_nine_exception_row_local_or_maximum_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ z ∈ H, bareDegree G z = 9)
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
      OrdinaryEnlargementStep G (bareRow G u) J ∧
      (OrdinaryLocal G J ∧ (J ∩ H).card = 5 ∧
        24 ≤ ∑ z ∈ J \ H, bareDegree G z ∨
       (¬ OrdinaryLocal G J ∧ ∃ K : Finset (Fin 67), G.IsIndepSet K ∧
        OrdinaryEnlargementStep G J K ∧ K.card = 11 ∧
        6 ≤ (K ∩ H).card ∧ (K ∩ H).card ≤ 7 ∧
        ((K ∩ H).card = 6 → (∑ z ∈ K \ H, bareDegree G z) = 25) ∧
        ((K ∩ H).card = 6 → effective G K = 74 ∧ bareContacts G K u = 7 ∧
          ∀ z ∈ (univ \ K).erase u, bareContacts G K z ≤ 2))) := by
  classical
  let I := bareRow G u
  have hIcard : I.card = 9 := by simpa [I] using (TwelveHighUpper.bare_row_card u).trans hu9
  have hIind : G.IsIndepSet I := TwelveHighUpper.bare_row_independent u
  have hIH : (I ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (I ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hILow : (I \ H).card = 6 := by
    have h := card_sdiff_add_card_inter I H
    omega
  have hIRow : bareContacts G I u = 9 := by
    change (I.filter (Bare G u)).card = 9
    have hSame : I.filter (Bare G u) = I :=
      filter_eq_self.mpr (fun z hz => (mem_filter.mp hz).2)
    rw [hSame,hIcard]
  have hUNotI : u ∉ I := by
    intro huI
    have hSelf : Bare G u u := (mem_filter.mp huI).2
    exact G.irrefl hSelf.1
  have hNotLocal : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine
      c.fourFree c.no14 hIind hLocal hIcard
    have hRaw := bareDegree_sum_eq_effective_add_excess hIind
    change (∑ z ∈ I, bareDegree G z) = effective G I + _ at hRaw
    have hEx := single_le_sum (s := univ \ I)
      (f := fun z => bareContacts G I z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ u,hUNotI⟩)
    have hHi : (∑ z ∈ I ∩ H, bareDegree G z) =
        ∑ _z ∈ I ∩ H, (9 : ℕ) := by
      apply sum_congr rfl
      intro z hz
      exact hGrade z (mem_inter.mp hz).2
    have hHi' : (∑ z ∈ I ∩ H, bareDegree G z) = 27 := by
      calc
        _ = ∑ _z ∈ I ∩ H, (9 : ℕ) := hHi
        _ = 27 := by simp [hIH]
    have hLo := sum_le_sum (s := I \ H) (g := fun _ => 5)
      (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
    rw [sum_const, smul_eq_mul, hILow] at hLo
    have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    have hUpper : (∑ z ∈ I, bareDegree G z) ≤ 57 := by omega
    have hExU : 7 ≤ bareContacts G I u - 2 := by rw [hIRow]
    omega
  have hKeep (K : Finset (Fin 67)) (m : ℕ) (hLost : (I \ K).card ≤ m) :
      9 ≤ bareContacts G K u + m := by
    have hPart := card_inter_add_card_sdiff I K
    have hSub : I ∩ K ⊆ K.filter (Bare G u) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
    have hCard := card_le_card hSub
    change (I ∩ K).card ≤ bareContacts G K u at hCard
    rw [hIcard] at hPart
    omega
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hIind hNotLocal
  have hJcard : J.card = 10 := by rw [hStep.size,hIcard]
  have hJcontacts := hKeep J 1 hStep.lost
  have huJ : u ∉ J := by
    intro huJ
    have hPos : 0 < bareContacts G J u := by omega
    obtain ⟨z,hz⟩ := card_pos.mp hPos
    have hzB := (mem_filter.mp hz).2
    have hzJ := (mem_filter.mp hz).1
    have hzu : z ≠ u := by
      intro he
      subst z
      exact G.irrefl hzB.1
    exact hJ huJ hzJ hzu.symm hzB.1
  have hJHighUpper : (J ∩ H).card ≤ 5 := by
    have hNewLost : (I \ J).card ≤ 1 := hStep.lost
    have hNew : (J \ I).card ≤ 2 := by
      have hIJ := card_sdiff_add_card_inter I J
      have hJPart := card_sdiff_add_card_inter J I
      rw [inter_comm J I] at hJPart
      rw [hIcard] at hIJ
      rw [hJcard] at hJPart
      omega
    have hHighSub : J ∩ H ⊆ (I ∩ H) ∪ (J \ I) := by
      intro z hz
      obtain ⟨hzJ,hzH⟩ := mem_inter.mp hz
      by_cases hzI : z ∈ I
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hzI,hzH⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hzJ,hzI⟩))
    have hHighCard := (card_le_card hHighSub).trans (card_union_le _ _)
    omega
  by_cases hJLocal : OrdinaryLocal G J
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten
      c.fourFree c.no14 hJ hJLocal hJcard
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ z ∈ J, bareDegree G z) = effective G J + _ at hRaw
    have hEx := single_le_sum (s := univ \ J)
      (f := fun z => bareContacts G J z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
    have hExU : 6 ≤ bareContacts G J u - 2 := by omega
    have hHigh : (∑ z ∈ J ∩ H, bareDegree G z) =
        ∑ _z ∈ J ∩ H, (9 : ℕ) := by
      apply sum_congr rfl
      intro z hz
      exact hGrade z (mem_inter.mp hz).2
    have hHigh' : (∑ z ∈ J ∩ H, bareDegree G z) = 9 * (J ∩ H).card := by
      calc
        _ = ∑ _z ∈ J ∩ H, (9 : ℕ) := hHigh
        _ = _ := by rw [sum_const, smul_eq_mul]; omega
    have hLow := sum_le_sum (s := J \ H) (g := fun _ => 5)
      (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    have hUpper : (∑ z ∈ J, bareDegree G z) ≤ 50 + 4 * (J ∩ H).card := by
      have hPart := card_sdiff_add_card_inter J H
      omega
    have hKLow : 24 ≤ ∑ z ∈ J \ H, bareDegree G z := by omega
    have hJwidth : (J ∩ H).card = 5 := by omega
    exact ⟨J,hJ,hStep,Or.inl ⟨hJLocal,hJwidth,hKLow⟩⟩
  · have hJNonlocal : ¬ OrdinaryLocal G J := hJLocal
    obtain ⟨K,hK,hSecond⟩ := exists_ordinary_enlargement_step hJ hJNonlocal
    have hKcard : K.card = 11 := by rw [hSecond.size,hJcard]
    have hIKLost : (I \ K).card ≤ 2 := by
      have hSub : I \ K ⊆ (I \ J) ∪ (J \ K) := by
        intro z hz
        by_cases hzJ : z ∈ J
        · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hzJ,(mem_sdiff.mp hz).2⟩))
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hzJ⟩))
      calc
        (I \ K).card ≤ ((I \ J) ∪ (J \ K)).card := card_le_card hSub
        _ ≤ (I \ J).card + (J \ K).card := card_union_le _ _
        _ ≤ 1 + 1 := Nat.add_le_add hStep.lost hSecond.lost
        _ = 2 := by decide
    have hKcontacts := hKeep K 2 hIKLost
    have huK : u ∉ K := by
      intro huK
      have hPos : 0 < bareContacts G K u := by omega
      obtain ⟨z,hz⟩ := card_pos.mp hPos
      have hzB := (mem_filter.mp hz).2
      have hzK := (mem_filter.mp hz).1
      have hzu : z ≠ u := by
        intro he
        subst z
        exact G.irrefl hzB.1
      exact hK huK hzK hzu.symm hzB.1
    have hMax : K.card = G.indepNum := hKcard.trans hAlpha.symm
    have hKLocal := ordinary_local_of_maximum_independent hK hMax
    have hFloor : 74 ≤ effective G K := effective_floor_at_local_eleven
      c.fourFree c.no14 hK hKLocal hKcard
    have hRaw := bareDegree_sum_eq_effective_add_excess hK
    change (∑ z ∈ K, bareDegree G z) = effective G K + _ at hRaw
    have hEx := single_le_sum (s := univ \ K)
      (f := fun z => bareContacts G K z - 2) (fun _ _ => Nat.zero_le _)
      (mem_sdiff.mpr ⟨mem_univ u,huK⟩)
    have hExU : 5 ≤ bareContacts G K u - 2 := by omega
    have hNew : (K \ I).card ≤ 4 := by
      have hSub : K \ I ⊆ (J \ I) ∪ (K \ J) := by
        intro z hz
        by_cases hzJ : z ∈ J
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hzJ,(mem_sdiff.mp hz).2⟩))
        · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1,hzJ⟩))
      have hCard := card_le_card hSub
      have hSum := card_union_le (J \ I) (K \ J)
      have hJnew : (J \ I).card ≤ 2 := by
        have hPart := card_sdiff_add_card_inter J I
        have hIpart := card_sdiff_add_card_inter I J
        rw [inter_comm J I] at hPart
        rw [hJcard] at hPart
        rw [hIcard] at hIpart
        have hLost := hStep.lost
        omega
      have hKnew : (K \ J).card ≤ 2 := by
        have hPart := card_sdiff_add_card_inter K J
        have hJpart := card_sdiff_add_card_inter J K
        rw [inter_comm K J] at hPart
        rw [hKcard] at hPart
        rw [hJcard] at hJpart
        have hLost := hSecond.lost
        omega
      omega
    have hHighSub : K ∩ H ⊆ (I ∩ H) ∪ (K \ I) := by
      intro z hz
      obtain ⟨hzK,hzH⟩ := mem_inter.mp hz
      by_cases hzI : z ∈ I
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hzI,hzH⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hzK,hzI⟩))
    have hHighCard := (card_le_card hHighSub).trans (card_union_le _ _)
    have hHighUpper : (K ∩ H).card ≤ 7 := by omega
    have hHigh : (∑ z ∈ K ∩ H, bareDegree G z) =
        ∑ _z ∈ K ∩ H, (9 : ℕ) := by
      apply sum_congr rfl
      intro z hz
      exact hGrade z (mem_inter.mp hz).2
    have hHigh' : (∑ z ∈ K ∩ H, bareDegree G z) = 9 * (K ∩ H).card := by
      calc
        _ = ∑ _z ∈ K ∩ H, (9 : ℕ) := hHigh
        _ = _ := by rw [sum_const, smul_eq_mul]; omega
    have hLow := sum_le_sum (s := K \ H) (g := fun _ => 5)
      (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at hSplit
    have hPartCard := card_sdiff_add_card_inter K H
    have hUpper : (∑ z ∈ K, bareDegree G z) ≤ 55 + 4 * (K ∩ H).card := by omega
    have hWidthLower : 6 ≤ (K ∩ H).card := by omega
    have hLowExact : (K ∩ H).card = 6 → (∑ z ∈ K \ H, bareDegree G z) = 25 := by
      intro hk
      omega
    have hSaturation : (K ∩ H).card = 6 → effective G K = 74 ∧
        bareContacts G K u = 7 ∧
        ∀ z ∈ (univ \ K).erase u, bareContacts G K z ≤ 2 := by
      intro hk
      have hLow25 := hLowExact hk
      have hHigh54 : (∑ z ∈ K ∩ H, bareDegree G z) = 54 := by
        rw [hHigh',hk]
      have hTotal79 : (∑ z ∈ K, bareDegree G z) = 79 := by
        rw [← hSplit,hLow25,hHigh54]
      have hExTotal : (∑ z ∈ univ \ K, (bareContacts G K z - 2)) = 5 := by omega
      have hExRoot : bareContacts G K u - 2 = 5 := by omega
      have huOutside : u ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _,huK⟩
      have hErase := sum_erase_add (univ \ K) (fun z => bareContacts G K z - 2) huOutside
      have hOther : (∑ z ∈ (univ \ K).erase u, (bareContacts G K z - 2)) = 0 := by
        rw [hExTotal] at hErase
        omega
      have hPoint (z : Fin 67) (hz : z ∈ (univ \ K).erase u) :
          bareContacts G K z ≤ 2 := by
        have hle := single_le_sum (s := (univ \ K).erase u)
          (f := fun w => bareContacts G K w - 2) (fun _ _ => Nat.zero_le _)
          hz
        rw [hOther] at hle
        omega
      exact ⟨by omega,by omega,hPoint⟩
    exact ⟨J,hJ,hStep,Or.inr ⟨hJNonlocal,K,hK,hSecond,hKcard,
      hWidthLower,hHighUpper,hLowExact,hSaturation⟩⟩

#print axioms rank_eleven_all_grade_nine_exception_row_local_or_maximum_profile

end Erdos151.Order67
