import Order67ThirteenHighNineGradeSevenSpokesFive

/-!
# The slot-counting conclusion at `t ≤ 2`

Reference: `Erdos 151 Order 67 Proof.md`, lines 3302-3304.

This module proves the missing slot-counting input `¬ enlargesIn G A K` for the
`t ≤ 2` grade-seven case at thirteen highs.  The argument is shorter than the
reference's private-slot count: an enlargement `T` is an independent eight-set
of `K`, and the effective floor shows that every omitted high outside `K` meets
`T`.  Since `u` is adjacent to at least six members of `T`, every omitted vertex
has a neighbour in `T`, and the private-fibre condition follows from the floor
as well; hence `T` is ordinary local.  The local degree budget at an eight-set
then reads `excess + deficit ≤ 2`, while the six bare contacts at `u` already
contribute excess four.  This contradiction closes the case unconditionally.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- An independent eight-set of high width at most two meets every omitted high
when all highs have bare grade at most seven. -/
theorem thirteen_nine_eight_meets_high_of_width_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hWidth : (J ∩ H).card ≤ 2)
    {v : Fin 67} (hvH : v ∈ H) (hvJ : v ∉ J) :
    0 < ordinaryContacts G J v := by
  classical
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hvx
    have h : 0 < ordinaryContacts G J v :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
    omega
  let I := insert v J
  have hI : G.IsIndepSet I := indep_insert_of_misses (I := J) (x := v) hJ hMiss
  have hI9 : I.card = 9 := by
    change (insert v J).card = 9
    rw [card_insert_of_notMem hvJ, hJ8]
  have hWidthI : (I ∩ H).card ≤ 3 := by
    have hSub : I ∩ H ⊆ insert v (J ∩ H) := by
      intro x hx
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with rfl | hxJ
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hxJ, hxH⟩)
    have hc : (insert v (J ∩ H)).card ≤ 3 := by
      rw [card_insert_of_notMem (fun h => hvJ (mem_of_mem_inter_left h))]
      omega
    exact (card_le_card hSub).trans hc
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  change 52 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 7)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  rw [hI9] at hPart
  have hExcessNonneg : 0 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := Nat.zero_le _
  omega

open Classical in
/-- At thirteen highs, ordinary independence nine, and bare grade at most seven,
no independent eight-set inside `K = lows H ∪ (H.filter (Bare G u))` retains
six bare neighbours of a grade-seven hub `u` with at most two high bare spokes. -/
theorem thirteen_nine_grade_seven_no_enlargement
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7)
    (ht : bareContacts G H u ≤ 2) :
    ¬ enlargesIn G ((univ : Finset (Fin 67)).filter (Bare G u))
      ((lows H) ∪ (H.filter (Bare G u))) := by
  classical
  let A : Finset (Fin 67) := (univ : Finset (Fin 67)).filter (Bare G u)
  let S : Finset (Fin 67) := H.filter (Bare G u)
  let L : Finset (Fin 67) := univ \ H
  let K : Finset (Fin 67) := L ∪ S
  let W : Finset (Fin 67) := H \ insert u S
  have hA7 : A.card = 7 := by simpa [A, bareDegree] using hu7
  have hScard : S.card = bareContacts G H u := by simp [S, bareContacts]
  have htS : S.card ≤ 2 := hScard.trans_le ht
  have huS : u ∉ S := by
    intro h
    have h' := h
    simp only [S, mem_filter] at h'
    exact G.irrefl h'.2.1
  have hLmem (x : Fin 67) : x ∈ L ↔ x ∉ H := by simp [L, mem_sdiff]
  have huL : u ∉ L := fun h => (hLmem u).mp h hu
  have huK : u ∉ K := by
    intro h
    have h' := h
    simp only [K, mem_union] at h'
    rcases h' with hL | hS
    · exact huL hL
    · exact huS hS
  rintro ⟨T, hTK', hTind, hTcard, hTlost⟩
  have hTK : T ⊆ K := by simpa [K, L, S, lows] using hTK'
  have hTKLS (x : Fin 67) (hx : x ∈ T) : x ∈ L ∪ S := by
    have h := hTK hx
    simpa [K] using h
  have hT8 : T.card = 8 := by rw [hTcard, hA7]
  have hTlost' : (A \ T).card ≤ 1 := by simpa [A] using hTlost
  have hTretain : 6 ≤ (T ∩ A).card := by
    have hPart := card_sdiff_add_card_inter A T
    rw [hA7] at hPart
    have hcomm : A ∩ T = T ∩ A := inter_comm A T
    rw [hcomm] at hPart
    omega
  have hSubA (x : Fin 67) (hx : x ∈ A) : Bare G u x := by
    have h := hx
    simp only [A, mem_filter, mem_univ, true_and] at h
    exact h
  have hTBare : 6 ≤ bareContacts G T u := by
    have hSub : T ∩ A ⊆ T.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).1, hSubA x (mem_inter.mp hx).2⟩
    exact hTretain.trans (card_le_card hSub)
  have huT : u ∉ T := fun h => huK (hTK h)
  have hTWidth : (T ∩ H).card ≤ 2 := by
    have hSub : T ∩ H ⊆ S := by
      intro x hx
      obtain ⟨hxT, hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp (hTKLS x hxT) with hxL | hxS
      · exact absurd hxH ((hLmem x).mp hxL)
      · exact hxS
    exact (card_le_card hSub).trans htS
  -- Every independent subset of `K` has at most eight vertices.
  have hKmax : ∀ Q ⊆ K, G.IsIndepSet Q → Q.card ≤ 8 := by
    intro Q hQK hQind
    by_contra hBig
    obtain ⟨I, hIQ, hI9⟩ := exists_subset_card_eq (show 9 ≤ Q.card by omega)
    have hIind : G.IsIndepSet I := hQind.mono (coe_subset.mpr hIQ)
    have hIK : I ⊆ K := hIQ.trans hQK
    have hIWidth : (I ∩ H).card ≤ 2 := by
      have hSub : I ∩ H ⊆ S := by
        intro x hx
        obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
        have hxK := hIK hxI
        have hxLS : x ∈ L ∪ S := by simpa [K] using hxK
        rcases mem_union.mp hxLS with hxL | hxS
        · exact absurd hxH ((hLmem x).mp hxL)
        · exact hxS
      exact (card_le_card hSub).trans htS
    have hFloor := effective_floor_at_local_nine hG hNo14 hIind
      (ordinary_local_of_maximum_independent hIind (hI9.trans hAlpha.symm)) hI9
    change 52 ≤ effective G I at hFloor
    have hRaw := bareDegree_sum_eq_effective_add_excess hIind
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    have hCap := independent_bare_sum_high_low_cap hLow (I := I) (r := 7)
      (fun x hx => hGrade x (mem_inter.mp hx).2)
    have hPart := card_sdiff_add_card_inter I H
    rw [hI9] at hPart
    have hExcessNonneg : 0 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := Nat.zero_le _
    omega
  -- Region cover: the universe splits into `K`, `W` and `{u}`.
  have hCover : ∀ x : Fin 67, x ∈ K ∨ x ∈ W ∨ x = u := by
    intro x
    by_cases hxH : x ∈ H
    · by_cases hxu : x = u
      · exact Or.inr (Or.inr hxu)
      · by_cases hb : Bare G u x
        · left
          show x ∈ L ∪ S
          exact mem_union_right L (by simp only [S, mem_filter]; exact ⟨hxH, hb⟩)
        · right; left
          show x ∈ H \ insert u S
          refine mem_sdiff.mpr ⟨hxH, ?_⟩
          intro hins
          rcases mem_insert.mp hins with hxu' | hxS
          · exact hxu hxu'
          · exact hb (by simp only [S, mem_filter] at hxS; exact hxS.2)
    · left
      show x ∈ L ∪ S
      exact mem_union_left S ((hLmem x).mpr hxH)
  have hDegree (v : Fin 67) (_ : v ∈ T) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  -- `T` is ordinary local.
  have hLocal : OrdinaryLocal G T := by
    constructor
    · intro x hxOut
      rcases hCover x with hxK | hxW | rfl
      · by_contra hno
        have hMiss : ∀ a ∈ T, ¬ G.Adj x a := by
          intro a ha hax
          exact hno ⟨a, ha, hax⟩
        have hIns : G.IsIndepSet (insert x T : Finset (Fin 67)) :=
          indep_insert_of_misses (I := T) (x := x) hTind hMiss
        have hInsK : insert x T ⊆ K := insert_subset hxK (by simpa [K] using hTK)
        have hCard9 : (insert x T).card = 9 := by
          rw [card_insert_of_notMem hxOut, hT8]
        have := hKmax (insert x T) hInsK hIns
        omega
      · have hxH : x ∈ H := by
          have h' := hxW
          simp only [W, mem_sdiff] at h'
          exact h'.1
        have hpos := thirteen_nine_eight_meets_high_of_width_le_two hG hNo14 hAlpha hLow hGrade
          hTind hT8 hTWidth hxH hxOut
        obtain ⟨a, ha⟩ := card_pos.mp hpos
        exact ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
      · obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (T ∩ A).card by omega)
        exact ⟨a, (mem_inter.mp ha).1, (hSubA a (mem_inter.mp ha).2).1⟩
    · intro a ha x y hx hy hne
      by_contra hmiss
      obtain ⟨hT'ind, hT'card⟩ := swap_two hTind ha hx hy hne hmiss
      have hT'9 : (insert x (insert y (T.erase a))).card = 9 := by
        rw [hT'card, hT8]
      have hT'sub : insert x (insert y (T.erase a)) ⊆ T ∪ ({x, y} : Finset (Fin 67)) := by
        intro z hz
        rcases mem_insert.mp hz with hzx | hz
        · rw [hzx]
          exact mem_union_right T (mem_insert_self _ _)
        rcases mem_insert.mp hz with hzy | hzE
        · rw [hzy]
          exact mem_union_right T (mem_insert_of_mem (mem_singleton_self _))
        · exact mem_union_left _ (mem_of_mem_erase hzE)
      have hT'width : ((insert x (insert y (T.erase a))) ∩ H).card ≤ 4 := by
        have hSub : (insert x (insert y (T.erase a))) ∩ H ⊆
            (T ∩ H) ∪ ({x, y} : Finset (Fin 67)) := by
          intro z hz
          obtain ⟨hzT', hzH⟩ := mem_inter.mp hz
          rcases mem_union.mp (hT'sub hzT') with hzT | hzxy
          · exact mem_union_left _ (mem_inter.mpr ⟨hzT, hzH⟩)
          · exact mem_union_right _ hzxy
        have hc : ((T ∩ H) ∪ ({x, y} : Finset (Fin 67))).card ≤ 4 := by
          have h1 := card_union_le (T ∩ H) ({x, y} : Finset (Fin 67))
          have h2 : ({x, y} : Finset (Fin 67)).card ≤ 2 := card_le_two
          omega
        exact (card_le_card hSub).trans hc
      have hT'A : 5 ≤ ((insert x (insert y (T.erase a))) ∩ A).card := by
        have hSub : T ∩ A ⊆ ((insert x (insert y (T.erase a))) ∩ A) ∪
            ({a} : Finset (Fin 67)) := by
          intro z hz
          obtain ⟨hzT, hzA⟩ := mem_inter.mp hz
          by_cases hza : z = a
          · exact mem_union_right _ (by rw [hza]; exact mem_singleton_self _)
          · refine mem_union_left _ (mem_inter.mpr ⟨?_, hzA⟩)
            exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hza, hzT⟩))
        have hle := card_le_card hSub
        have hle2 := card_union_le
          ((insert x (insert y (T.erase a))) ∩ A) ({a} : Finset (Fin 67))
        simp only [card_singleton] at hle2
        omega
      have huT' : u ∉ insert x (insert y (T.erase a)) := by
        intro huT'
        obtain ⟨z, hz⟩ := card_pos.mp
          (show 0 < ((insert x (insert y (T.erase a))) ∩ A).card by omega)
        have hzT' := (mem_inter.mp hz).1
        have hzA := hSubA z (mem_inter.mp hz).2
        have hzu : u ≠ z := fun h => G.irrefl (h ▸ hzA.1)
        exact hT'ind huT' hzT' hzu hzA.1
      have hT'bare : 5 ≤ bareContacts G (insert x (insert y (T.erase a))) u := by
        have hSub : (insert x (insert y (T.erase a))) ∩ A ⊆
            (insert x (insert y (T.erase a))).filter (Bare G u) := by
          intro z hz
          exact mem_filter.mpr ⟨(mem_inter.mp hz).1, hSubA z (mem_inter.mp hz).2⟩
        exact hT'A.trans (card_le_card hSub)
      have hFloor := effective_floor_at_local_nine hG hNo14 hT'ind
        (ordinary_local_of_maximum_independent hT'ind (hT'9.trans hAlpha.symm)) hT'9
      change 52 ≤ effective G (insert x (insert y (T.erase a))) at hFloor
      have hRaw := bareDegree_sum_eq_effective_add_excess hT'ind
      change (∑ z ∈ insert x (insert y (T.erase a)), bareDegree G z) =
        effective G (insert x (insert y (T.erase a))) + _ at hRaw
      have hCap := independent_bare_sum_high_low_cap hLow
        (I := insert x (insert y (T.erase a))) (r := 7)
        (fun z hz => hGrade z (mem_inter.mp hz).2)
      have hPart := card_sdiff_add_card_inter (insert x (insert y (T.erase a))) H
      rw [hT'9] at hPart
      have hExcess : 3 ≤ ∑ z ∈ univ \ insert x (insert y (T.erase a)),
          (bareContacts G (insert x (insert y (T.erase a))) z - 2) := by
        have hmem : u ∈ univ \ insert x (insert y (T.erase a)) :=
          mem_sdiff.mpr ⟨mem_univ u, huT'⟩
        have hsingle := single_le_sum (s := univ \ insert x (insert y (T.erase a)))
          (f := fun z => bareContacts G (insert x (insert y (T.erase a))) z - 2)
          (fun _ _ => Nat.zero_le _) hmem
        omega
      omega
  have hBudget := ordinary_local_deficit_private_excess_bound (P := ∅) hG hTind hLocal
    (empty_subset _) (by simp) (fun v hv => hDegree v hv)
  rw [hT8] at hBudget
  simp only [card_empty, add_zero] at hBudget
  have hExcess : 4 ≤ ∑ z ∈ univ \ T, (bareContacts G T z - 2) := by
    have hmem : u ∈ univ \ T := mem_sdiff.mpr ⟨mem_univ u, huT⟩
    have hsingle := single_le_sum (s := univ \ T)
      (f := fun z => bareContacts G T z - 2)
      (fun _ _ => Nat.zero_le _) hmem
    omega
  have hDeficitNonneg : 0 ≤ ∑ v ∈ T, (13 - G.degree v) := Nat.zero_le _
  omega

open Classical in
/-- At thirteen highs and ordinary independence nine, a grade-seven high with at
most two high bare neighbours is impossible. -/
theorem thirteen_nine_grade_seven_t_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7)
    (ht : bareContacts G H u ≤ 2) : False :=
  thirteen_nine_grade_seven_t_le_two_close hG hNo14 hH hAlpha hLow hSpokes hGrade hu hu7 ht
    (thirteen_nine_grade_seven_no_enlargement hG hNo14 hH hAlpha hLow hGrade hu hu7 ht)

#print axioms thirteen_nine_eight_meets_high_of_width_le_two
#print axioms thirteen_nine_grade_seven_no_enlargement
#print axioms thirteen_nine_grade_seven_t_le_two

open Classical in
/-- At thirteen highs and ordinary independence nine, a grade-seven high has at
most four low bare spokes, i.e. at least three high bare neighbours. -/
theorem thirteen_nine_grade_seven_spokes_le_four
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) :
    spokes G H u ≤ 4 := by
  by_contra! h5
  have hsplit := bare_grade_spoke_split (G := G) (H := H) u
  have ht : bareContacts G H u ≤ 2 := by omega
  exact thirteen_nine_grade_seven_t_le_two hG hNo14 hH hAlpha hLow hSpokes hGrade hu hu7 ht

#print axioms thirteen_nine_grade_seven_spokes_le_four

end Erdos151.Order67.ElevenHighThirteen
