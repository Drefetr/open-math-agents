import Order67AtMostTwoHighVerifiedFloors

/-! Low-induced ordinary incidence and the at-most-three-high branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A maximum independent subset of an induced vertex set has at most two
ordinary-private vertices per anchor. Its ordinary contacts into that
vertex set therefore satisfy the usual two-per-outsider bound. -/
theorem induced_maximum_independent_contact_floor
    {G : SimpleGraph (Fin 67)} {I L : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hI : G.IsIndepSet I) (hIL : I ⊆ L)
    (hMax : ∀ J ⊆ L, G.IsIndepSet J → J.card ≤ I.card) :
    2 * (L.card - I.card) ≤
      (∑ a ∈ I, (L.filter (G.Adj a)).card) + 2 * I.card := by
  let O := L \ I
  let contact (x : Fin 67) := (I.filter (G.Adj x)).card
  let F := O.filter fun x => contact x = 1
  let fiber (a : Fin 67) := F.filter fun x => I.filter (G.Adj x) = {a}
  have hDom (x : Fin 67) (hx : x ∈ O) : 0 < contact x := by
    obtain ⟨hxL, hxI⟩ := mem_sdiff.mp hx
    by_contra! hZero
    have hMiss : ∀ a ∈ I, ¬ G.Adj x a := by
      intro a ha hxa
      have hp : 0 < contact x := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩⟩
      omega
    have hSub : insert x I ⊆ L := insert_subset hxL hIL
    have hInd := indep_insert_of_misses hI hMiss
    have h := hMax (insert x I) hSub hInd
    rw [card_insert_of_notMem hxI] at h
    omega
  have hFiberPrivate (a x : Fin 67) (hx : x ∈ fiber a) : OrdinaryPrivateAt G I a x := by
    obtain ⟨hxF, hEq⟩ := mem_filter.mp hx
    have hxO : x ∈ O := (mem_filter.mp hxF).1
    have haN : a ∈ I.filter (G.Adj x) := by rw [hEq]; simp
    refine ⟨(mem_sdiff.mp hxO).2, (mem_filter.mp haN).2, ?_⟩
    intro b hb hne hxb
    have hbN : b ∈ I.filter (G.Adj x) := mem_filter.mpr ⟨hb, hxb⟩
    rw [hEq] at hbN
    exact hne (mem_singleton.mp hbN)
  have hFiberClique (a : Fin 67) (ha : a ∈ I) : G.IsClique (fiber a : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNot
    have hxP := hFiberPrivate a x hx
    have hyP := hFiberPrivate a y hy
    have hxL : x ∈ L := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
    have hyL : y ∈ L := (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
    let J := insert x (insert y (I.erase a))
    have hErase : G.IsIndepSet (I.erase a) := by
      intro u hu v hv hne huv
      exact hI (mem_of_mem_erase hu) (mem_of_mem_erase hv) hne huv
    have hY : G.IsIndepSet (insert y (I.erase a) : Finset (Fin 67)) :=
      indep_insert_of_misses hErase (fun v hv => hyP.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hJ : G.IsIndepSet J := indep_insert_of_misses hY (by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hNot
      · exact hxP.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv))
    have hSub : J ⊆ L := insert_subset hxL (insert_subset hyL ((erase_subset a I).trans hIL))
    have hxNew : x ∉ insert y (I.erase a) := by simp [hxy, hxP.1]
    have hyNew : y ∉ I.erase a := fun hyI => hyP.1 (mem_of_mem_erase hyI)
    have hCard : J.card = I.card + 1 := by
      dsimp [J]
      rw [card_insert_of_notMem hxNew, card_insert_of_notMem hyNew, card_erase_of_mem ha]
      have := card_pos.mpr ⟨a, ha⟩
      omega
    have h := hMax J hSub hJ
    omega
  have hFiberCap (a : Fin 67) (ha : a ∈ I) : (fiber a).card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hT, hCard⟩ := exists_subset_card_eq (show 3 ≤ (fiber a).card by omega)
    have hTri : G.IsNClique 3 T := ⟨(hFiberClique a ha).subset hT, hCard⟩
    exact hG _ (hTri.insert (a := a) fun x hx => (hFiberPrivate a x (hT hx)).2.1.symm)
  have hDisjoint : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint (fiber a) (fiber b) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab (singleton_inj.mp ((mem_filter.mp hxa).2.symm.trans (mem_filter.mp hxb).2))
  have hUnion : I.biUnion fiber = F := by
    ext x
    simp only [mem_biUnion]
    constructor
    · rintro ⟨a, _, hx⟩
      exact (mem_filter.mp hx).1
    · intro hx
      have hOne : (I.filter (G.Adj x)).card = 1 := (mem_filter.mp hx).2
      obtain ⟨a, ha⟩ := card_eq_one.mp hOne
      have haN : a ∈ I.filter (G.Adj x) := by rw [ha]; simp
      exact ⟨a, (mem_filter.mp haN).1, mem_filter.mpr ⟨hx, ha⟩⟩
  have hPrivate : F.card ≤ 2 * I.card := by
    rw [← hUnion, card_biUnion hDisjoint]
    simpa [Nat.mul_comm] using (sum_le_sum (s := I) hFiberCap)
  have hCount : (∑ a ∈ I, (L.filter (G.Adj a)).card) = ∑ x ∈ O, contact x := by
    have hAt (a : Fin 67) (ha : a ∈ I) :
        (L.filter (G.Adj a)).card = (O.bipartiteAbove G.Adj a).card := by
      congr 1
      ext x
      simp only [mem_filter, mem_bipartiteAbove, O, mem_sdiff]
      exact ⟨fun ⟨hxL, hax⟩ => ⟨⟨hxL, fun hxI => hI ha hxI hax.ne hax⟩, hax⟩,
        fun ⟨hxO, hax⟩ => ⟨hxO.1, hax⟩⟩
    rw [sum_congr rfl hAt, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    apply sum_congr rfl
    intro x _
    congr 1
    ext a
    simp [contact, G.adj_comm x a]
  have hEach (x : Fin 67) (hx : x ∈ O) :
      2 ≤ contact x + (if contact x = 1 then 1 else 0) := by
    have hp := hDom x hx
    by_cases hOne : contact x = 1 <;> simp [hOne] <;> omega
  have hTotal := sum_le_sum (s := O) hEach
  have hFcount : (∑ x ∈ O, if contact x = 1 then 1 else 0) = F.card := by
    rw [← sum_filter]
    simp [F]
  simp only [sum_add_distrib] at hTotal
  rw [hFcount] at hTotal
  have hOcard : O.card = L.card - I.card := card_sdiff_of_subset hIL
  simp only [sum_const, smul_eq_mul] at hTotal
  rw [hOcard, ← hCount] at hTotal
  omega

open Classical in
/-- At independence ten, the 63 floor requires at least three high
anchors in every maximum independent ten-set. -/
theorem ten_independent_high_count_ge_three
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hJ : G.IsIndepSet J) (hSize : J.card = 10) : 3 ≤ (J ∩ H).card := by
  have hLocal := ordinary_local_of_maximum_independent hJ (by omega)
  have hFloor := effective_floor_at_local_ten hG hNo14 hJ hLocal hSize
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  have hCap := independent_bare_sum_high_low_cap hLow (r := 10) (I := J)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPartition := card_sdiff_add_card_inter J H
  omega

open Classical in
/-- At independence ten, if there are at most three highs, a low nine-set
would be local and violate the 52 floor. -/
theorem ten_independence_low_set_card_le_eight
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hJ : G.IsIndepSet J) (hJLow : J ⊆ univ \ H) : J.card ≤ 8 := by
  have hBound := hJ.card_le_indepNum
  by_contra! hLarge
  have hEmpty : J ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact (mem_sdiff.mp (hJLow (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2
  have hSize9 : J.card = 9 := by
    by_contra hNot9
    have hSize10 : J.card = 10 := by omega
    have hHigh := ten_independent_high_count_ge_three hG hNo14 hAlpha hLow hJ hSize10
    simp [hEmpty] at hHigh
  have hLocal : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hSize10 : K.card = 10 := by have := hStep.size; omega
    have hGrowth : (K ∩ H).card ≤ 2 := by
      have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
      have h := enlargement_chain_high_count (H := H) hChain
      simp [hEmpty] at h
      omega
    have hHigh := ten_independent_high_count_ge_three hG hNo14 hAlpha hLow hK hSize10
    omega
  have hFloor := effective_floor_at_local_nine hG hNo14 hJ hLocal hSize9
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  have hCap : (∑ v ∈ J, bareDegree G v) ≤ 45 := by
    have h := sum_le_sum (s := J) (fun v hv => hLow v (mem_sdiff.mp (hJLow hv)).2)
    simpa [hSize9] using h
  omega

open Classical in
/-- The ordinary degree is the sum of the contacts into a high set and its
complement. -/
theorem ordinary_degree_high_low_partition
    (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) :
    ((univ \ H).filter (G.Adj v)).card + (H.filter (G.Adj v)).card = G.degree v := by
  let N := G.neighborFinset v
  have hHigh : N.filter (fun w => w ∈ H) = H.filter (G.Adj v) := by
    ext w
    simp [N, and_comm]
  have hLow : N.filter (fun w => w ∉ H) = (univ \ H).filter (G.Adj v) := by
    ext w
    simp [N, and_comm]
  have h := card_filter_add_card_filter_not (s := N) (fun w => w ∈ H)
  rw [hHigh, hLow] at h
  change _ = N.card at h
  rw [show N.card = G.degree v by simp [N]] at h
  omega

open Classical in
/-- Given the predecessor lower bound on ordinary independence, at most
three high vertices force a safe fourteen-set. -/
theorem safe_fourteen_of_at_most_three_highs_of_independence_nine
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hAlpha : 9 ≤ G.indepNum) (hHigh : highCount G ≤ 3) :
    ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S := by
  by_contra hNo
  have hNo14 : ∀ S, Safe G S → S.card ≤ 13 := by
    intro S hSafe
    by_contra! hLarge
    exact hNo ⟨S, by omega, hSafe⟩
  have hUpper : G.indepNum ≤ 13 := indepNum_le_thirteen_of_no_safe_fourteen hNo
  let H := univ.filter fun v => 6 ≤ bareDegree G v
  let L := univ \ H
  have hH : H.card ≤ 3 := hHigh
  have hH3 : H.card = 3 := by
    by_contra hNot
    have hAtMostTwo : highCount G ≤ 2 := by change H.card ≤ 2; omega
    exact hNo (safe_fourteen_of_at_most_two_highs_of_independence_nine hG hAlpha hAtMostTwo)
  have hL : L.card = 64 := by
    dsimp [L]
    simp [card_sdiff, hH3]
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    have hNot : ¬ 6 ≤ bareDegree G v := fun h => hv (mem_filter.mpr ⟨mem_univ _, h⟩)
    omega
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hInd : G.IsIndepSet I := hI.isIndepSet
  have hSize : I.card = G.indepNum := hI.card_eq
  have hLocal := ordinary_local_of_maximum_independent hInd hSize
  have hGrade (v : Fin 67) : bareDegree G v ≤ G.indepNum := bare_degree_le_independence_number G v
  have hWidth : (I ∩ H).card ≤ 3 := (card_le_card inter_subset_right).trans hH
  have hPartition := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hInd
  have hCap := independent_bare_sum_high_low_cap hLow (r := G.indepNum)
    (I := I) (fun v _ => hGrade v)
  have hCases : G.indepNum = 9 ∨ G.indepNum = 10 ∨ G.indepNum = 11 ∨
      G.indepNum = 12 ∨ G.indepNum = 13 := by omega
  rcases hCases with h9 | h10 | h11 | h12 | h13
  · have hI9 : I.card = 9 := by omega
    have hFloor := effective_floor_at_local_nine hG hNo14 hInd hLocal hI9
    have hLowMax (J : Finset (Fin 67)) (hJL : J ⊆ L) (hJ : G.IsIndepSet J) : J.card ≤ 8 :=
      nine_independence_low_set_card_le_eight hG hNo14 h9 hLow hJ hJL
    have hSome : ∃ u ∈ H, 8 ≤ bareContacts G L u := by
      by_contra! hSpokes
      have hSpokeSum : (∑ v ∈ I ∩ H, bareContacts G L v) ≤ 7 * (I ∩ H).card := by
        simpa [Nat.mul_comm] using
          (sum_le_sum (s := I ∩ H) (fun v hv => by
            have h := hSpokes v (mem_inter.mp hv).2
            omega) : (∑ v ∈ I ∩ H, bareContacts G L v) ≤ ∑ _v ∈ I ∩ H, 7)
      have hMarked := effective_sum_add_low_contacts_to_highs_le (H := H) hInd
        (fun v hv => hLow v (mem_sdiff.mp hv).2)
      have hOmitted := card_sdiff_add_card_inter H I
      have hOmitted' : (H \ I).card + (I ∩ H).card = H.card := by
        simpa [inter_comm] using hOmitted
      change (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + _ ≤
        5 * (I \ H).card + (∑ v ∈ I ∩ H, bareContacts G L v) + 2 * (H \ I).card at hMarked
      omega
    obtain ⟨u, huH, huSpokes⟩ := hSome
    let C := L.filter (Bare G u)
    have hCSub : C ⊆ L := filter_subset _ _
    have hCInd : G.IsIndepSet C := bareNeighbors_independent G L u
    have hC8 : C.card = 8 := by
      have hMax := hLowMax C hCSub hCInd
      change 8 ≤ C.card at huSpokes
      omega
    have hCMax : ∀ J ⊆ L, G.IsIndepSet J → J.card ≤ C.card := by
      intro J hJL hJ
      have h := hLowMax J hJL hJ
      omega
    have hInc := induced_maximum_independent_contact_floor hG hCInd hCSub hCMax
    rw [hL, hC8] at hInc
    have hLowSum : 96 ≤ ∑ v ∈ C, (L.filter (G.Adj v)).card := by omega
    let q := fun v => (H.filter (G.Adj v)).card
    have hQPos (v : Fin 67) (hv : v ∈ C) : 1 ≤ q v := by
      have huv : Bare G u v := (mem_filter.mp hv).2
      exact card_pos.mpr ⟨u, mem_filter.mpr ⟨huH, huv.1.symm⟩⟩
    have hQSumLow : 8 ≤ ∑ v ∈ C, q v := by
      have h := sum_le_sum (s := C) hQPos
      simpa [hC8] using h
    have hDegreeSum : (∑ v ∈ C, G.degree v) ≤ 104 := by
      have h := sum_le_sum (s := C) (fun v _ => hDegree v)
      simpa [hC8] using h
    have hSplit : (∑ v ∈ C, (L.filter (G.Adj v)).card) + (∑ v ∈ C, q v) =
        ∑ v ∈ C, G.degree v := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)
    have hQSum : (∑ _v ∈ C, (1 : Nat)) = ∑ v ∈ C, q v := by
      simp only [sum_const, smul_eq_mul, mul_one]
      rw [hC8]
      omega
    have hQEach := (sum_eq_sum_iff_of_le (fun v hv => hQPos v hv)).mp hQSum
    have hwPos : 0 < (H.erase u).card := by rw [card_erase_of_mem huH, hH3]; decide
    obtain ⟨w, hw⟩ := card_pos.mp hwPos
    have hwH := mem_of_mem_erase hw
    have hwMiss (v : Fin 67) (hv : v ∈ C) : ¬ G.Adj w v := by
      intro hwv
      have huMem : u ∈ H.filter (G.Adj v) :=
        mem_filter.mpr ⟨huH, ((mem_filter.mp hv).2).1.symm⟩
      have hEq : H.filter (G.Adj v) = {u} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr huMem) (by
          have h := hQEach v hv
          change 1 = (H.filter (G.Adj v)).card at h
          simp only [card_singleton]
          omega)).symm
      have hwMem : w ∈ H.filter (G.Adj v) := mem_filter.mpr ⟨hwH, hwv.symm⟩
      rw [hEq] at hwMem
      exact (mem_erase.mp hw).1 (mem_singleton.mp hwMem)
    let J := insert w C
    have hwOut : w ∉ C := fun hwC => (mem_sdiff.mp (hCSub hwC)).2 hwH
    have hJInd : G.IsIndepSet J := indep_insert_of_misses hCInd hwMiss
    have hJ9 : J.card = 9 := by simp [J, hwOut, hC8]
    have hJLocal := ordinary_local_of_maximum_independent hJInd (by omega)
    have hJFloor := effective_floor_at_local_nine hG hNo14 hJInd hJLocal hJ9
    have hJRaw := bareDegree_sum_eq_effective_add_excess hJInd
    have hJWidth : (J ∩ H).card ≤ 1 := by
      have hSub : J ∩ H ⊆ {w} := by
        intro v hv
        obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
        rcases mem_insert.mp hvJ with rfl | hvC
        · exact mem_singleton_self _
        · exact ((mem_sdiff.mp (hCSub hvC)).2 hvH).elim
      simpa using card_le_card hSub
    have hJCap := independent_bare_sum_high_low_cap hLow (I := J) (r := 9)
      (fun v _ => (hGrade v).trans_eq h9)
    have hJPart := card_sdiff_add_card_inter J H
    omega
  · have hI10 : I.card = 10 := by omega
    have hFloor := effective_floor_at_local_ten hG hNo14 hInd hLocal hI10
    have hThree := ten_independent_high_count_ge_three hG hNo14 h10 hLow hInd hI10
    have hAllHigh : H ⊆ I := by
      have hEq : I ∩ H = H := eq_of_subset_of_card_le inter_subset_right (by omega)
      intro v hv
      have hv' : v ∈ I ∩ H := by rw [hEq]; exact hv
      exact (mem_inter.mp hv').1
    have hHighEight (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 := by
      let N := univ.filter (Bare G v)
      have hNLow : N ⊆ L := by
        intro w hw
        obtain ⟨_, hvw⟩ := mem_filter.mp hw
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro hwH
        exact hInd (mem_inter.mp hv).1 (hAllHigh hwH) hvw.1.ne hvw.1
      have hNInd : G.IsIndepSet N := bareNeighbors_independent G univ v
      have hN := ten_independence_low_set_card_le_eight hG hNo14 h10 hLow hNInd hNLow
      simpa [N, bareDegree] using hN
    have hCapEight := independent_bare_sum_high_low_cap hLow (r := 8) (I := I) hHighEight
    omega
  · have hI11 : I.card = 11 := by omega
    have hFloor := effective_floor_at_local_eleven hG hNo14 hInd hLocal hI11
    rw [h11] at hCap
    omega
  · have hI12 : I.card = 12 := by omega
    have hFloor := effective_floor_at_local_twelve hG hNo14 hInd hLocal hI12
    rw [h12] at hCap
    omega
  · have hI13 : I.card = 13 := by omega
    have hFloor := effective_floor_at_independent_thirteen hNo14 hInd hI13
    rw [h13] at hCap
    omega

end Erdos151.Order67

#print axioms Erdos151.Order67.induced_maximum_independent_contact_floor
#print axioms Erdos151.Order67.safe_fourteen_of_at_most_three_highs_of_independence_nine
