import Order67ThirteenHighTenLowPure

/-!
# More low-pure types at independence ten

This module completes the `b = 9, c >= 6` and `b = 8, c >= 7` cases of the
low-purity classification.  In both cases a hypothetical non-bare low neighbour
`x` creates an independent set `C ∪ {x} ∪ N_H(v)`, and the local nine/ten floors
are exceeded by its bare sum and the excess at `v`.
-/

namespace Erdos151.Order67.ThirteenHighTen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem ten_low_pure_of_nine_bare_of_six_le_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v : Fin 67} (hb : bareDegree G v = 9) (hc : 6 ≤ spokes G H v) :
    LowPure G H v := by
  classical
  intro x hxLow hvx
  by_contra hxNotBare
  let C := (lows H).filter (Bare G v)
  let B := H.filter (Bare G v)
  let CB : Finset (Fin 67) := C ∪ B
  have hCcard : C.card = spokes G H v := rfl
  have hBcard : B.card = bareContacts G H v := rfl
  have hsplit := Erdos151.Order67.ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
  have hBsize : B.card = 9 - spokes G H v := by omega
  have hCind : G.IsIndepSet ((C : Finset (Fin 67)) : Set (Fin 67)) :=
    bareNeighbors_independent G (lows H) v
  have hBind : G.IsIndepSet ((B : Finset (Fin 67)) : Set (Fin 67)) :=
    bareNeighbors_independent G H v
  have hxNotC : x ∉ C := fun h => hxNotBare (mem_filter.mp h).2
  have hxNotB : x ∉ B := fun h => hxNotBare (mem_filter.mp h).2
  have hxNotCB : x ∉ CB := by
    intro h
    have h' : x ∈ C ∪ B := by simpa [CB] using h
    rcases mem_union.mp h' with hC | hB
    exacts [hxNotC hC, hxNotB hB]
  have hxNonadjC : ∀ c ∈ C, ¬ G.Adj x c := by
    intro c hcC hxc
    exact (mem_filter.mp hcC).2.2 ⟨x, hvx.symm, hxc⟩
  have hxNonadjB : ∀ b ∈ B, ¬ G.Adj x b := by
    intro b hbB hxb
    exact (mem_filter.mp hbB).2.2 ⟨x, hvx.symm, hxb⟩
  have hCB : ∀ c ∈ C, ∀ b ∈ B, ¬ G.Adj c b := by
    intro c hcC b hbB hcb
    exact (mem_filter.mp hbB).2.2 ⟨c, (mem_filter.mp hcC).2.1.symm, hcb⟩
  have hCBind : G.IsIndepSet ((CB : Finset (Fin 67)) : Set (Fin 67)) := by
    intro a ha b hb hab hadj
    have ha' : a ∈ C ∪ B := by simpa [CB] using ha
    have hb' : b ∈ C ∪ B := by simpa [CB] using hb
    rcases mem_union.mp ha' with haC | haB <;> rcases mem_union.mp hb' with hbC | hbB
    · exact hCind haC hbC hab hadj
    · exact hCB a haC b hbB hadj
    · exact hCB b hbC a haB hadj.symm
    · exact hBind haB hbB hab hadj
  have hI : G.IsIndepSet (((insert x CB) : Finset (Fin 67)) : Set (Fin 67)) :=
    indep_insert_of_misses (I := CB) (x := x) hCBind (by
      intro z hz
      have hz' : z ∈ C ∪ B := by simpa [CB] using hz
      rcases mem_union.mp hz' with hzC | hzB
      · exact hxNonadjC z hzC
      · exact hxNonadjB z hzB)
  have hIdisj : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzB
    exact (mem_sdiff.mp (filter_subset _ _ hzC)).2 (mem_filter.mp hzB).1
  have hIcard : (insert x CB).card = 10 := by
    change (insert x (C ∪ B)).card = 10
    rw [card_insert_of_notMem (by simpa [CB] using hxNotCB),
      card_union_of_disjoint hIdisj, hCcard, hBsize]
    omega
  have hFloor : 63 ≤ effective G (insert x CB) :=
    effective_floor_at_local_ten hG hNo14 hI
      (ordinary_local_of_maximum_independent hI (hIcard.trans hAlpha.symm)) hIcard
  have hLowEq : (insert x CB) \ H = insert x C := by
    apply Finset.ext
    intro z
    simp only [CB, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hzH⟩
      rcases hz with rfl | hzC | hzB
      · exact Or.inl rfl
      · exact Or.inr hzC
      · exact absurd (mem_filter.mp hzB).1 hzH
    · rintro (rfl | hzC)
      · exact ⟨Or.inl rfl, hxLow⟩
      · exact ⟨Or.inr (Or.inl hzC), (mem_sdiff.mp (filter_subset _ _ hzC)).2⟩
  have hHighEq : (insert x CB) ∩ H = B := by
    apply Finset.ext
    intro z
    simp only [CB, Finset.mem_inter, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hzH⟩
      rcases hz with rfl | hzC | hzB
      · exact absurd hzH hxLow
      · exact absurd hzH (mem_sdiff.mp (mem_filter.mp hzC).1).2
      · exact hzB
    · rintro hzB
      exact ⟨Or.inr (Or.inr hzB), (mem_filter.mp hzB).1⟩
  have hLowSum : (∑ z ∈ (insert x CB) \ H, bareDegree G z) ≤
      5 * ((insert x CB) \ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := (insert x CB) \ H) (fun z hz => hLow z (mem_sdiff.mp hz).2)
  have hHighSum : (∑ z ∈ (insert x CB) ∩ H, bareDegree G z) ≤
      10 * ((insert x CB) ∩ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := (insert x CB) ∩ H)
        (fun z _ => thirteen_ten_bare_degree_le_ten hAlpha z)
  have hCut := sum_sdiff (f := bareDegree G)
    (show (insert x CB) ∩ H ⊆ insert x CB from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  have hLowCard : ((insert x CB) \ H).card = C.card + 1 := by
    rw [hLowEq, card_insert_of_notMem hxNotC]
  have hHighCard : ((insert x CB) ∩ H).card = B.card := by rw [hHighEq]
  have hBup : (∑ z ∈ insert x CB, bareDegree G z) ≤
      5 * (C.card + 1) + 10 * B.card := by omega
  have hExcess : 7 ≤ ∑ z ∈ univ \ insert x CB,
      (bareContacts G (insert x CB) z - 2) := by
    have hvNot : v ∉ insert x CB := by
      intro h
      have h' : v ∈ insert x (C ∪ B) := by simpa [CB] using h
      rcases mem_insert.mp h' with rfl | hCB'
      · exact hvx.ne rfl
      rcases mem_union.mp hCB' with hC | hB
      · exact (mem_filter.mp hC).2.1.ne rfl
      · exact (mem_filter.mp hB).2.1.ne rfl
    have hmem : v ∈ univ \ insert x CB := mem_sdiff.mpr ⟨mem_univ _, hvNot⟩
    have hsingle := single_le_sum (s := univ \ insert x CB)
      (f := fun z => bareContacts G (insert x CB) z - 2)
      (fun _ _ => Nat.zero_le _) hmem
    have hcontacts : bareContacts G (insert x CB) v = 9 := by
      change ((insert x CB).filter (Bare G v)).card = 9
      have hEq : (insert x CB).filter (Bare G v) = C ∪ B := by
        apply Finset.ext
        intro z
        simp only [CB, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨hz, hzBare⟩
          rcases hz with rfl | hzC | hzB
          · exact absurd hzBare hxNotBare
          · exact Or.inl hzC
          · exact Or.inr hzB
        · rintro (hzC | hzB)
          · exact ⟨Or.inr (Or.inl hzC), (mem_filter.mp hzC).2⟩
          · exact ⟨Or.inr (Or.inr hzB), (mem_filter.mp hzB).2⟩
      rw [hEq, card_union_of_disjoint hIdisj, hCcard, hBsize]
      omega
    have hcontact : 7 ≤ bareContacts G (insert x CB) v - 2 := by omega
    exact hcontact.trans hsingle
  have hEff := bareDegree_sum_eq_effective_add_excess hI
  change (∑ z ∈ insert x CB, bareDegree G z) = effective G (insert x CB) +
    ∑ z ∈ univ \ insert x CB, (bareContacts G (insert x CB) z - 2) at hEff
  omega

#print axioms ten_low_pure_of_nine_bare_of_six_le_spokes

open Classical in
theorem ten_low_pure_of_eight_bare_of_seven_le_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v : Fin 67} (hb : bareDegree G v = 8) (hc : 7 ≤ spokes G H v) :
    LowPure G H v := by
  classical
  intro x hxLow hvx
  by_contra hxNotBare
  let C := (lows H).filter (Bare G v)
  let B := H.filter (Bare G v)
  let CB : Finset (Fin 67) := C ∪ B
  have hCcard : C.card = spokes G H v := rfl
  have hBcard : B.card = bareContacts G H v := rfl
  have hsplit := Erdos151.Order67.ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
  have hBsize : B.card = 8 - spokes G H v := by omega
  have hBle : B.card ≤ 1 := by omega
  have hCind : G.IsIndepSet ((C : Finset (Fin 67)) : Set (Fin 67)) :=
    bareNeighbors_independent G (lows H) v
  have hBind : G.IsIndepSet ((B : Finset (Fin 67)) : Set (Fin 67)) :=
    bareNeighbors_independent G H v
  have hxNotC : x ∉ C := fun h => hxNotBare (mem_filter.mp h).2
  have hxNotB : x ∉ B := fun h => hxNotBare (mem_filter.mp h).2
  have hxNotCB : x ∉ CB := by
    intro h
    have h' : x ∈ C ∪ B := by simpa [CB] using h
    rcases mem_union.mp h' with hC | hB
    exacts [hxNotC hC, hxNotB hB]
  have hxNonadjC : ∀ c ∈ C, ¬ G.Adj x c := by
    intro c hcC hxc
    exact (mem_filter.mp hcC).2.2 ⟨x, hvx.symm, hxc⟩
  have hxNonadjB : ∀ b ∈ B, ¬ G.Adj x b := by
    intro b hbB hxb
    exact (mem_filter.mp hbB).2.2 ⟨x, hvx.symm, hxb⟩
  have hCB : ∀ c ∈ C, ∀ b ∈ B, ¬ G.Adj c b := by
    intro c hcC b hbB hcb
    exact (mem_filter.mp hbB).2.2 ⟨c, (mem_filter.mp hcC).2.1.symm, hcb⟩
  have hCBind : G.IsIndepSet ((CB : Finset (Fin 67)) : Set (Fin 67)) := by
    intro a ha b hb hab hadj
    have ha' : a ∈ C ∪ B := by simpa [CB] using ha
    have hb' : b ∈ C ∪ B := by simpa [CB] using hb
    rcases mem_union.mp ha' with haC | haB <;> rcases mem_union.mp hb' with hbC | hbB
    · exact hCind haC hbC hab hadj
    · exact hCB a haC b hbB hadj
    · exact hCB b hbC a haB hadj.symm
    · exact hBind haB hbB hab hadj
  let J : Finset (Fin 67) := insert x CB
  have hJ : G.IsIndepSet ((J : Finset (Fin 67)) : Set (Fin 67)) :=
    indep_insert_of_misses (I := CB) (x := x) hCBind (by
      intro z hz
      have hz' : z ∈ C ∪ B := by simpa [CB] using hz
      rcases mem_union.mp hz' with hzC | hzB
      · exact hxNonadjC z hzC
      · exact hxNonadjB z hzB)
  have hIdisj : Disjoint C B := by
    apply Finset.disjoint_left.mpr
    intro z hzC hzB
    exact (mem_sdiff.mp (filter_subset _ _ hzC)).2 (mem_filter.mp hzB).1
  have hJ9 : J.card = 9 := by
    change (insert x (C ∪ B)).card = 9
    rw [card_insert_of_notMem (by simpa [CB] using hxNotCB),
      card_union_of_disjoint hIdisj, hCcard, hBsize]
    omega
  have hvJ : v ∉ J := by
    intro h
    have h' : v ∈ insert x (C ∪ B) := by simpa [J, CB] using h
    rcases mem_insert.mp h' with rfl | hCB'
    · exact hvx.ne rfl
    rcases mem_union.mp hCB' with hC | hB
    · exact (mem_filter.mp hC).2.1.ne rfl
    · exact (mem_filter.mp hB).2.1.ne rfl
  have hJbare : bareContacts G J v = 8 := by
    change (J.filter (Bare G v)).card = 8
    have hEq : J.filter (Bare G v) = C ∪ B := by
      apply Finset.ext
      intro z
      simp only [J, CB, Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨hz, hzBare⟩
        rcases hz with rfl | hzC | hzB
        · exact absurd hzBare hxNotBare
        · exact Or.inl hzC
        · exact Or.inr hzB
      · rintro (hzC | hzB)
        · exact ⟨Or.inr (Or.inl hzC), (mem_filter.mp hzC).2⟩
        · exact ⟨Or.inr (Or.inr hzB), (mem_filter.mp hzB).2⟩
    rw [hEq, card_union_of_disjoint hIdisj, hCcard, hBsize]
    omega
  have hJH : J ∩ H = B := by
    apply Finset.ext
    intro z
    simp only [J, CB, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨hz, hzH⟩
      rcases hz with rfl | hzC | hzB
      · exact absurd hzH hxLow
      · exact absurd hzH (mem_sdiff.mp (mem_filter.mp hzC).1).2
      · exact hzB
    · rintro hzB
      exact ⟨Or.inr (Or.inr hzB), (mem_filter.mp hzB).1⟩
  have hJHcard : (J ∩ H).card = B.card := by rw [hJH]
  have hPartJH : (J \ H).card + (J ∩ H).card = 9 := by
    rw [card_sdiff_add_card_inter]
    exact hJ9
  by_cases hLocal : OrdinaryLocal G J
  · have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hJ9
    have hLowSum : (∑ z ∈ J \ H, bareDegree G z) ≤ 5 * (J \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := J \ H) (fun z hz => hLow z (mem_sdiff.mp hz).2)
    have hHighSum : (∑ z ∈ J ∩ H, bareDegree G z) ≤ 10 * (J ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := J ∩ H) (fun z _ => thirteen_ten_bare_degree_le_ten hAlpha z)
    have hCut := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    have hExcess : 5 ≤ ∑ z ∈ univ \ J, (bareContacts G J z - 2) := by
      have hmem : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _, hvJ⟩
      have hsingle := single_le_sum (s := univ \ J)
        (f := fun z => bareContacts G J z - 2) (fun _ _ => Nat.zero_le _) hmem
      have hcontact : 5 ≤ bareContacts G J v - 2 := by omega
      exact hcontact.trans hsingle
    have hEff := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ z ∈ J, bareDegree G z) = effective G J +
      ∑ z ∈ univ \ J, (bareContacts G J z - 2) at hEff
    omega
  · obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hLocal
    have hK10 : K.card = 10 := by rw [hStep.size, hJ9]
    have hKlocal : OrdinaryLocal G K :=
      ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
    have hFloorK : 63 ≤ effective G K :=
      effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
    have hkeep : 7 ≤ bareContacts G K v := by
      have hsub : J.filter (Bare G v) \ K ⊆ J \ K := by
        intro z hz
        exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hz).1).1, (mem_sdiff.mp hz).2⟩
      have hlost : (J.filter (Bare G v) \ K).card ≤ 1 :=
        (card_le_card hsub).trans hStep.lost
      have hpart := card_sdiff_add_card_inter (J.filter (Bare G v)) K
      have hJbare' : (J.filter (Bare G v)).card = 8 := by
        change bareContacts G J v = 8 at hJbare
        exact hJbare
      rw [hJbare'] at hpart
      have hinter : (J.filter (Bare G v) ∩ K).card ≤ (K.filter (Bare G v)).card := by
        apply card_le_card
        intro z hz
        exact mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
      change 7 ≤ (K.filter (Bare G v)).card
      omega
    have hkeepB : 7 ≤ bareContacts G K v := hkeep
    change 7 ≤ (K.filter (Bare G v)).card at hkeep
    have hvK : v ∉ K := by
      intro hvK
      obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (K.filter (Bare G v)).card by omega)
      exact hK hvK (mem_filter.mp hc).1 (mem_filter.mp hc).2.1.ne (mem_filter.mp hc).2.1
    have hHighK : (K ∩ H).card ≤ 3 := by
      have hsub : K ∩ H ⊆ B ∪ (K \ J) := by
        intro z hz
        obtain ⟨hzK, hzH⟩ := mem_inter.mp hz
        by_cases hzJ : z ∈ J
        · exact mem_union.mpr (Or.inl (hJH ▸ mem_inter.mpr ⟨hzJ, hzH⟩))
        · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hzK, hzJ⟩))
      have hdiff : (K \ J).card ≤ 2 := by
        have hpart1 : (K \ J).card + (K ∩ J).card = K.card :=
          card_sdiff_add_card_inter K J
        have hpart2 : (J \ K).card + (J ∩ K).card = J.card :=
          card_sdiff_add_card_inter J K
        rw [inter_comm J K] at hpart2
        have hsize : K.card = J.card + 1 := hStep.size
        have hlost : (J \ K).card ≤ 1 := hStep.lost
        omega
      have hcard := card_le_card hsub
      have hunion := card_union_le B (K \ J)
      omega
    have hBK : (∑ z ∈ K, bareDegree G z) ≤ 65 := by
      have hHighSum : (∑ z ∈ K ∩ H, bareDegree G z) ≤ 10 * (K ∩ H).card := by
        simpa [Nat.mul_comm] using
          sum_le_sum (s := K ∩ H) (fun z _ => thirteen_ten_bare_degree_le_ten hAlpha z)
      have hLowSum : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
        simpa [Nat.mul_comm] using
          sum_le_sum (s := K \ H) (fun z hz => hLow z (mem_sdiff.mp hz).2)
      have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
      rw [sdiff_inter_self_left] at hCut
      have hcard : (K \ H).card + (K ∩ H).card = 10 := by
        rw [card_sdiff_add_card_inter]
        exact hK10
      omega
    have hExcessK : 5 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
      have hmem : v ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, hvK⟩
      have hsingle := single_le_sum (s := univ \ K)
        (f := fun z => bareContacts G K z - 2) (fun _ _ => Nat.zero_le _) hmem
      have hcontact : 5 ≤ bareContacts G K v - 2 := by omega
      exact hcontact.trans hsingle
    have hEff := bareDegree_sum_eq_effective_add_excess hK
    change (∑ z ∈ K, bareDegree G z) = effective G K +
      ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hEff
    omega

#print axioms ten_low_pure_of_eight_bare_of_seven_le_spokes

end Erdos151.Order67.ThirteenHighTen
