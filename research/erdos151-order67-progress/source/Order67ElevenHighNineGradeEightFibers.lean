import Order67ElevenHighNineGradeEightBudget
import Order67ElevenHighTenSevenNeighbor

/-! Excluding five or six bare low spokes at grade eight and independence nine. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem private_pair_retains_neighbors {u a x y : Fin 67}
    {A : Finset (Fin 67)} (hA : G.IsIndepSet A) (hA8 : A.card = 8)
    (hOld : ∀ z ∈ A, Bare G u z) (ha : a ∈ A)
    (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
    (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
    let J := insert x (insert y (A.erase a))
    G.IsIndepSet J ∧ J.card = 9 ∧ u ∉ J ∧ 7 ≤ bareContacts G J u ∧
      (A \ H).card ≤ bareContacts G (J \ H) u + 1 := by
  dsimp only
  let J := insert x (insert y (A.erase a))
  obtain ⟨hJ, hSize⟩ := swap_two hA ha hx hy hxy hMiss
  change J.card = A.card + 1 at hSize
  have hLost : (A \ J).card ≤ 1 := by
    have hSub : A \ J ⊆ {a} := by
      intro z hz
      obtain ⟨hzA, hzJ⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra hne
      exact hzJ (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne, hzA⟩)))
    simpa using card_le_card hSub
  have hChain : EnlargementChain A J 1 := .step hSize hLost (.refl J)
  obtain ⟨huJ, hRetain⟩ := retained_center_contact hOld hJ hChain (by omega)
  have hLow := enlargement_chain_retains_lows hChain (empty_subset A) (sdiff_subset : A \ H ⊆ A)
    (by simp)
  have hLowSub : ((A \ H) ∩ J) ⊆ (J \ H).filter (Bare G u) := by
    intro z hz
    obtain ⟨hzA, hzJ⟩ := mem_inter.mp hz
    obtain ⟨hzA, hzH⟩ := mem_sdiff.mp hzA
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ, hzH⟩, hOld z hzA⟩
  have hLowKeeps : ((A \ H) ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hLowSub
  change G.IsIndepSet J ∧ J.card = 9 ∧ u ∉ J ∧ 7 ≤ bareContacts G J u ∧
    (A \ H).card ≤ bareContacts G (J \ H) u + 1
  change A.card - 1 ≤ bareContacts G J u at hRetain
  simp only [empty_sdiff, card_empty, Nat.sub_zero] at hLow
  exact ⟨hJ, by omega, huJ, by omega, by omega⟩

open Classical in
private theorem max_nine_rules_out_private_triple (hAlpha : G.indepNum = 9)
    {A : Finset (Fin 67)} (hA : G.IsIndepSet A) (hA8 : A.card = 8)
    (a : Fin 67) (ha : a ∈ A) (T : Finset (Fin 67)) (hT3 : T.card = 3)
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
  have hCap := hI.card_le_indepNum
  omega

open Classical in
theorem Context.nine_grade_eight_spokes_le_four (c : Context G H)
    (hAlpha : G.indepNum = 9) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) (hU8 : bareDegree G u = 8) :
    spokes G H u ≤ 4 := by
  by_contra! hU5
  let A := univ.filter (Bare G u)
  let C := A \ H
  let B := A ∩ H
  have hA8 : A.card = 8 := hU8
  have hCSpokes : C.card = spokes G H u := by
    have hEq : C = (lows H).filter (Bare G u) := by ext v; simp [A, C, lows]; tauto
    exact congrArg card hEq
  have hC5 : 5 ≤ C.card := by omega
  have hC6 : C.card ≤ 6 := by have := hSpokes u hu; omega
  have hPart : C.card + B.card = A.card := card_sdiff_add_card_inter A H
  have hB3 : B.card ≤ 3 := by omega
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have hOld (x : Fin 67) (hx : x ∈ A) : Bare G u x := (mem_filter.mp hx).2
  have huA : u ∉ A := fun hx => (hOld u hx).1.ne rfl
  have hDom : ∀ x ∉ A, ∃ a ∈ A, G.Adj x a := by
    by_contra! hMiss
    obtain ⟨x, hx, hMiss⟩ := hMiss
    let J := insert x A
    have hJ : G.IsIndepSet J := indep_insert_of_misses hA hMiss
    have hJ9 : J.card = 9 := by
      change (insert x A).card = 9
      rw [card_insert_of_notMem hx, hA8]
    have hLost : A \ J = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x A)
    have hChain : EnlargementChain A J 1 := .step (by omega) (by simp [hLost]) (.refl J)
    obtain ⟨huJ, _⟩ := retained_center_contact hOld hJ hChain (by omega)
    have hAll : 8 ≤ bareContacts G J u := by
      rw [← hA8]
      exact card_le_card (show A ⊆ J.filter (Bare G u) from
        fun v hv => mem_filter.mpr ⟨mem_insert_of_mem hv, hOld v hv⟩)
    have hSub : J ∩ H ⊆ insert x B := by
      intro y hy
      obtain ⟨hyJ, hyH⟩ := mem_inter.mp hy
      rcases mem_insert.mp hyJ with rfl | hyA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hyA, hyH⟩)
    have hWidth := (card_le_card hSub).trans (card_insert_le x B)
    have hBound := c.nine_grade_eight_centered_width_cap hAlpha hGrade hJ hJ9 huJ hAll
    omega
  have hPair (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y) (hxy : x ≠ y)
      (hKind : C.card = 6 ∨ a ∈ H ∨ x ∉ H) : G.Adj x y := by
    by_contra hMiss
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hSize, huJ, hKeep, hKeepLow⟩ :=
      private_pair_retains_neighbors (H := H) hA hA8 hOld ha hx hy hxy hMiss
    change C.card ≤ bareContacts G (J \ H) u + 1 at hKeepLow
    have hWidth : (J ∩ H).card ≤ 4 := by
      rcases hKind with hSix | haH | hxL
      · have hSub : J ∩ H ⊆ insert x (insert y B) := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_self _ _
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩))
        have hCard := card_le_card hSub
        have hxInsert := card_insert_le x (insert y B)
        have hyInsert := card_insert_le y B
        omega
      · have hSub : J ∩ H ⊆ insert x (insert y (B.erase a)) := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_self _ _
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_of_mem (mem_insert_self _ _)
          · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
              ⟨ne_of_mem_erase hzJ, mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩⟩))
        have hCard := card_le_card hSub
        have hxInsert := card_insert_le x (insert y (B.erase a))
        have hyInsert := card_insert_le y (B.erase a)
        rw [card_erase_of_mem (show a ∈ B from mem_inter.mpr ⟨ha, haH⟩)] at hyInsert
        omega
      · have hSub : J ∩ H ⊆ insert y B := by
          intro z hz
          obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact (hxL hzH).elim
          rcases mem_insert.mp hzJ with rfl | hzJ
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩)
        exact (card_le_card hSub).trans ((card_insert_le y B).trans (by omega))
    exact c.nine_grade_eight_no_retained_small_width hAlpha hGrade (I := J) hJ hSize
      (mem_sdiff.mpr ⟨hu, huJ⟩) hKeep (by omega) hWidth
  by_cases hSix : C.card = 6
  · have hLocal : OrdinaryLocal G A :=
      ⟨hDom, fun a ha x y hx hy hxy => hPair a ha x y hx hy hxy (Or.inl hSix)⟩
    have hCap := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree hA hLocal
      (empty_subset A) (by simp) (fun v _ => c.degree v)
    have hBare : bareContacts G A u = A.card := by
      change (A.filter (Bare G u)).card = A.card
      rw [filter_eq_self.mpr hOld]
    have hCharge := single_le_sum (s := univ \ A) (f := fun v => bareContacts G A v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huA⟩)
    simp only [hA8] at hCap
    omega
  have hC5Eq : C.card = 5 := by omega
  have hB3Eq : B.card = 3 := by omega
  have hMixed (a : Fin 67) (ha : a ∈ A) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G A a x) (hy : OrdinaryPrivateAt G A a y)
      (hxL : x ∉ H) (hxy : x ≠ y) : G.Adj x y :=
    hPair a ha x y hx hy hxy (Or.inr (Or.inr hxL))

  let O := univ \ A
  let F (a : Fin 67) := fiber G A O a
  let L (a : Fin 67) := fiber G A (O \ H) a
  let U (a : Fin 67) := fiber G A (O ∩ H) a
  let P := oneContact G A O
  have hFPrivate (a x : Fin 67) (hx : x ∈ F a) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hHCap (a : Fin 67) (ha : a ∈ B) : (F a).card ≤ 2 := by
    have hClique : G.IsClique (F a : Set (Fin 67)) := by
      intro x hx y hy hNe
      exact hPair a (mem_inter.mp ha).1 x y (hFPrivate a x hx) (hFPrivate a y hy) hNe
        (Or.inr (Or.inl (mem_inter.mp ha).2))
    exact fiber_card_le_two c.fourFree hClique
  have hFPart (a : Fin 67) : (F a).card = (L a).card + (U a).card := by
    have hLEq : L a = (F a).filter (· ∉ H) := by
      ext x
      simp only [L, F, fiber, mem_filter, mem_sdiff]
      tauto
    have hUEq : U a = (F a).filter (· ∈ H) := by
      ext x
      simp only [U, F, fiber, mem_filter, mem_inter]
      tauto
    have h := card_filter_add_card_filter_not (s := F a) (fun x => x ∈ H)
    rw [← hUEq, ← hLEq] at h
    omega
  have hLWeight (a : Fin 67) (ha : a ∈ C) : 5 * (F a).card ≤ 10 + 3 * (U a).card := by
    rw [hFPart]
    exact ordinary_private_fiber_weight_bound c.fourFree hMixed (max_nine_rules_out_private_triple hAlpha hA hA8) (mem_sdiff.mp ha).1
  have hW := sum_le_sum (s := C) hLWeight
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hC5Eq] at hW
  have hHS := sum_le_sum (s := B) hHCap
  simp only [sum_const, smul_eq_mul, hB3Eq] at hHS
  have hUS : (∑ a ∈ A, (U a).card) = (oneContact G A (O ∩ H)).card :=
    sum_fiber_sizes G A (O ∩ H)
  have hUCap : (oneContact G A (O ∩ H)).card ≤ 7 := by
    have hSub : oneContact G A (O ∩ H) ⊆ (H \ A).erase u := by
      intro x hx
      obtain ⟨hxO, hxH⟩ := mem_inter.mp (mem_filter.mp hx).1
      have hxA := (mem_sdiff.mp hxO).2
      refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨hxH, hxA⟩⟩
      intro h
      subst x
      have hOne : (A.filter (G.Adj u)).card = 1 := (mem_filter.mp hx).2
      have hAdj : A.filter (G.Adj u) = A :=
        filter_eq_self.mpr (fun w hw => (mem_filter.mp hw).2.1)
      rw [hAdj, hA8] at hOne
      omega
    have h := card_le_card hSub
    have huOut : u ∈ H \ A := mem_sdiff.mpr ⟨hu, huA⟩
    rw [card_erase_of_mem huOut] at h
    have hPart := c.high_partition A
    change (H \ A).card + B.card = 11 at hPart
    omega
  have hUAll : (∑ a ∈ C, (U a).card) ≤ 7 := by
    have hSub := sum_le_sum_of_subset_of_nonneg (f := fun a => (U a).card) (sdiff_subset : C ⊆ A)
      (fun _ _ _ => Nat.zero_le _)
    change (∑ a ∈ C, (U a).card) ≤ ∑ a ∈ A, (U a).card at hSub
    omega
  have hSumF : (∑ a ∈ C, (F a).card) + (∑ a ∈ B, (F a).card) = P.card := by
    have hSum := sum_sdiff (f := fun a => (F a).card) (show B ⊆ A from inter_subset_left)
    change (∑ a ∈ A \ (A ∩ H), (F a).card) + (∑ a ∈ B, (F a).card) = _ at hSum
    rw [sdiff_inter_self_left] at hSum
    exact hSum.trans (sum_fiber_sizes G A O)
  have hPCap : P.card ≤ 20 := by omega
  have hCardCenter : A.filter (G.Adj u) = A :=
    filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2.1)
  have hExtra := single_le_sum (s := O) (f := fun x => (A.filter (G.Adj x)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huA⟩)
  rw [hCardCenter, hA8] at hExtra
  have hInc := ordinary_private_card_add_degree_sum hA hDom
  change (∑ x ∈ A, G.degree x) + P.card =
    2 * (67 - A.card) + (∑ x ∈ O, ((A.filter (G.Adj x)).card - 2)) at hInc
  have hDegreeCap := sum_le_sum (s := A) (fun x _ => c.degree x)
  simp only [sum_const, smul_eq_mul, hA8] at hDegreeCap
  have hD13 (x : Fin 67) (hx : x ∈ A) : G.degree x = 13 := by
    have hLe := c.degree x
    have hRest := sum_le_sum (s := A.erase x) (fun w _ => c.degree w)
    simp only [sum_const, smul_eq_mul, card_erase_of_mem hx, hA8] at hRest
    have hFull := sum_erase_add A (fun w => G.degree w) hx
    omega
  -- Without a five-high fiber, the five low anchors can carry at most thirteen privates.
  have hU5 : ∃ a ∈ C, (U a).card = 5 := by
    by_contra! hNoFive
    have hEach (a : Fin 67) (ha : a ∈ C) : 2 * (F a).card ≤ 4 + (U a).card := by
      have hW := hLWeight a ha
      have hPart := hFPart a
      have hNotFive := hNoFive a ha
      omega
    have hSum := sum_le_sum (s := C) hEach
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hC5Eq] at hSum
    omega
  obtain ⟨a, ha, ha5⟩ := hU5
  let X := U a
  have hX5 : X.card = 5 := ha5
  have haA : a ∈ A := (mem_sdiff.mp ha).1
  have haLow : a ∉ H := (mem_sdiff.mp ha).2
  have hXOutside (x : Fin 67) (hx : x ∈ X) : x ∈ H \ A := by
    obtain ⟨hxO, hxH⟩ := mem_inter.mp (mem_filter.mp hx).1
    exact mem_sdiff.mpr ⟨hxH, (mem_sdiff.mp hxO).2⟩
  have hXPrivate (x : Fin 67) (hx : x ∈ X) : OrdinaryPrivateAt G A a x :=
    fiber_private hx (mem_sdiff.mp (hXOutside x hx)).2
  have hXNoCenter (x : Fin 67) (hx : x ∈ X) : ¬ G.Adj u x := by
    intro hEdge
    exact (hOld a haA).2 ⟨x, hEdge.symm, (hXPrivate x hx).2.1⟩
  have hNoLargeIndep (T : Finset (Fin 67)) (hSub : T ⊆ X) (hT : G.IsIndepSet T) :
      T.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    exact max_nine_rules_out_private_triple hAlpha hA hA8 a haA R hR3
      (fun x hx => hXPrivate x (hSub (hRT hx))) (hT.mono (coe_subset.mpr hRT))
  have hBGrade (v : Fin 67) (hv : v ∈ B) : bareDegree G v ≤ 7 := by
    have hCap := hGrade v (mem_inter.mp hv).2
    by_contra! hLarge
    have h8 : bareDegree G v = 8 := by omega
    have hOrd := independence_nine_grade_eight_degree_le_ten c.fourFree hAlpha h8
    have h13 := hD13 v (mem_inter.mp hv).1
    omega
  -- Each member of the five-high fiber has a nonneighbor in the fiber.
  -- Its pair swap must meet the centered bare floor, forcing both new grades to be eight.
  have hXGrade (x : Fin 67) (hx : x ∈ X) : bareDegree G x = 8 := by
    obtain ⟨y, hy, hxy, hMiss⟩ : ∃ y ∈ X, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra! hAll
      have hInd : G.IsIndepSet (X.erase x : Finset (Fin 67)) := by
        intro v hv w hw _ hEdge
        have hvX := mem_of_mem_erase hv
        have hwX := mem_of_mem_erase hw
        exact four_clique_absurd c.fourFree (hXPrivate v hvX).2.1.symm
          (hXPrivate w hwX).2.1.symm hEdge (hXPrivate x hx).2.1
          (hAll v hvX (ne_of_mem_erase hv).symm) (hAll w hwX (ne_of_mem_erase hw).symm)
      have hCap := hNoLargeIndep (X.erase x) (erase_subset _ _) hInd
      rw [card_erase_of_mem hx, hX5] at hCap
      omega
    let J := insert x (insert y (A.erase a))
    obtain ⟨hJ, hJ9, huJ, hKeep, _⟩ := private_pair_retains_neighbors (H := H)
      hA hA8 hOld haA (hXPrivate x hx) (hXPrivate y hy) hxy hMiss
    change 7 ≤ bareContacts G J u at hKeep
    have hFloor := c.nine_floor hAlpha (I := J) hJ hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess (I := J) hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hCharge := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huJ⟩)
    have hOldRaw := independent_bare_sum_high_low_cap c.lowGrade (I := A.erase a) (r := 7)
      (fun z hz => hBGrade z (mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1,
        (mem_inter.mp hz).2⟩))
    have hPart := card_sdiff_add_card_inter (A.erase a) H
    rw [card_erase_of_mem haA, hA8] at hPart
    have hOldHigh : ((A.erase a) ∩ H).card ≤ 3 := by
      have hSub : (A.erase a) ∩ H ⊆ B := fun z hz =>
        mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩
      exact (card_le_card hSub).trans hB3Eq.le
    have hxOut : x ∉ insert y (A.erase a) := by simp [hxy, (hXPrivate x hx).1]
    have hyOut : y ∉ A.erase a := fun hyA => (hXPrivate y hy).1 (mem_of_mem_erase hyA)
    have hxCap := hGrade x (mem_sdiff.mp (hXOutside x hx)).1
    have hyCap := hGrade y (mem_sdiff.mp (hXOutside y hy)).1
    change (∑ v ∈ insert x (insert y (A.erase a)), bareDegree G v) = _ at hRaw
    rw [sum_insert hxOut, sum_insert hyOut] at hRaw
    omega
  let D := (H \ A).erase u \ X
  have huOut : u ∈ H \ A := mem_sdiff.mpr ⟨hu, huA⟩
  have hXSub : X ⊆ (H \ A).erase u := by
    intro x hx
    refine mem_erase.mpr ⟨?_, hXOutside x hx⟩
    intro h
    subst x
    have hSize := card_erase_of_mem haA
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (A.erase a).card by omega)
    exact (hXPrivate u hx).2.2 b (mem_of_mem_erase hb) (ne_of_mem_erase hb) (hOld b (mem_of_mem_erase hb)).1
  have hD2 : D.card = 2 := by
    have hCut := c.high_partition A
    change (H \ A).card + B.card = 11 at hCut
    change ((H \ A).erase u \ X).card = 2
    rw [card_sdiff_of_subset hXSub, card_erase_of_mem huOut, hX5]
    omega
  -- The five private highs need ten bare high contacts, all to the two remaining highs.
  have hNeed (x : Fin 67) (hx : x ∈ X) : 2 ≤ bareContacts G D x := by
    have hxH := (mem_sdiff.mp (hXOutside x hx)).1
    have hSplit := bare_grade_spoke_split (G := G) (H := H) x
    have hCap := hSpokes x hxH
    have hB8 := hXGrade x hx
    have hSub : H.filter (Bare G x) ⊆ D.filter (Bare G x) := by
      intro y hy
      obtain ⟨hyH, hxy⟩ := mem_filter.mp hy
      have hyA : y ∉ A := by
        intro hyA
        exact (hXPrivate x hx).2.2 y hyA (fun h => haLow (h ▸ hyH)) hxy.1
      have hyu : y ≠ u := fun h => hXNoCenter x hx (h ▸ hxy.1.symm)
      have hyX : y ∉ X := fun hyX =>
        hxy.2 ⟨a, (hXPrivate x hx).2.1.symm, (hXPrivate y hyX).2.1.symm⟩
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr
        ⟨hyu, mem_sdiff.mpr ⟨hyH, hyA⟩⟩, hyX⟩, hxy⟩
    have hCard : bareContacts G H x ≤ bareContacts G D x := card_le_card hSub
    omega
  have hDemand := sum_le_sum (s := X) hNeed
  simp only [sum_const, smul_eq_mul, hX5] at hDemand
  rw [sum_bareContacts_comm] at hDemand
  have hSupply := sum_le_sum (s := D) fun v _ =>
    hNoLargeIndep (X.filter (Bare G v)) (filter_subset _ _) (bareNeighbors_independent G X v)
  simp only [sum_const, smul_eq_mul, hD2] at hSupply
  change (∑ v ∈ D, bareContacts G X v) ≤ 2 * 2 at hSupply
  omega

#print axioms Context.nine_grade_eight_spokes_le_four

end
end Erdos151.Order67.ElevenHighThirteen
