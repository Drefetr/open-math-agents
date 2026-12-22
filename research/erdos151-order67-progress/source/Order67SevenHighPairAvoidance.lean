import Order67AtMostFiveHighCommon
import Order67TenAnchorResidueBudget

/-! Avoiding two high vertices at the ordinary independence-nine rank. -/

namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
private theorem maximum_independent_contacts_with_excess {G : SimpleGraph (Fin 67)}
    {I K : Finset (Fin 67)} (hG : G.CliqueFree 4) (hI : G.IsIndepSet I) (hIK : I ⊆ K)
    (hMax : ∀ J ⊆ K, G.IsIndepSet J → J.card ≤ I.card) :
    2 * (K.card - I.card) + (∑ x ∈ K \ I, (ordinaryContacts G I x - 2)) ≤
      (∑ a ∈ I, ordinaryContacts G K a) + 2 * I.card := by
  have hNo : ¬ enlargesIn G I K := by
    rintro ⟨J, hJK, hJ, hSize, _⟩
    have := hMax J hJK hJ
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hI hIK hNo
  have hPrivate : (oneContact G I (K \ I)).card ≤ 2 * I.card := by
    rw [← sum_fiber_sizes]
    simpa [Nat.mul_comm] using (sum_le_sum (s := I) fun a ha => fiber_card_le_two hG (hFib a ha))
  have hCross : (∑ x ∈ K \ I, ordinaryContacts G I x) = ∑ a ∈ I, ordinaryContacts G K a := by
    rw [show (∑ x ∈ K \ I, ordinaryContacts G I x) = ∑ a ∈ I, ordinaryContacts G (K \ I) a from
      sum_induced_cross_contacts_comm I (K \ I)]
    apply sum_congr rfl
    intro a ha
    have hFilter : (K \ I).filter (G.Adj a) = K.filter (G.Adj a) := by
      ext x
      simp only [mem_filter, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1, h.2⟩,
        fun h => ⟨⟨h.1, fun hxI => hI ha hxI h.2.ne h.2⟩, h.2⟩⟩
    simp only [ordinaryContacts, hFilter]
  have hPoint (x : Fin 67) (hx : x ∈ K \ I) :
      2 + (ordinaryContacts G I x - 2) =
        ordinaryContacts G I x + (if ordinaryContacts G I x = 1 then 1 else 0) := by
    have := hDom x hx
    split <;> omega
  have hSum := sum_congr rfl hPoint
  rw [sum_add_distrib, sum_add_distrib, hCross, ← sum_filter] at hSum
  simp only [sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hIK] at hSum
  change _ + _ = _ + (oneContact G I (K \ I)).card at hSum
  omega

open Classical in
private theorem twice_deleted_independent_eight_contacts {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {u v : Fin 67} (hG : G.CliqueFree 4)
    (hDegree : ∀ x, G.degree x ≤ 13) (huv : u ≠ v) (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hIK : I ⊆ univ \ {u, v})
    (hMax : ∀ J ⊆ univ \ {u, v}, G.IsIndepSet J → J.card ≤ 8) :
    ordinaryContacts G I u + ordinaryContacts G I v +
      (∑ x ∈ (univ \ {u, v}) \ I, (ordinaryContacts G I x - 2)) ≤ 6 := by
  let U : Finset (Fin 67) := {u, v}
  let K := univ \ U
  have hK : K.card = 65 := by simp [K, U, card_sdiff, card_pair huv]
  have hInc := maximum_independent_contacts_with_excess hG hI hIK (by
    intro J hJK hJ
    rw [hI8]
    exact hMax J hJK hJ)
  have hTotal : (∑ x ∈ I, G.degree x) ≤ 104 := by
    simpa [hI8] using (sum_le_sum (s := I) fun x _ => hDegree x)
  have hSplit : (∑ x ∈ I, ordinaryContacts G K x) + (∑ x ∈ I, ordinaryContacts G U x) =
      ∑ x ∈ I, G.degree x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => ordinary_degree_high_low_partition G U x)
  have hCross : (∑ x ∈ I, ordinaryContacts G U x) = ordinaryContacts G I u + ordinaryContacts G I v := by
    change (∑ x ∈ I, (U.filter (G.Adj x)).card) = _
    rw [← sum_induced_cross_contacts_comm I U]
    simp [U, sum_insert (notMem_singleton.mpr huv), ordinaryContacts]
  rw [hCross] at hSplit
  change 2 * (K.card - I.card) + _ ≤ (∑ x ∈ I, ordinaryContacts G K x) + _ at hInc
  rw [hK, hI8] at hInc
  omega

open Classical in
/-- Six bare neighbors supply pair avoidance once their high part is small
enough that adding the second omitted high cannot reach the effective floor. -/
theorem nine_or_fewer_high_pair_avoidable_from_six_bare_neighbors {G : SimpleGraph (Fin 67)}
    {H C : Finset (Fin 67)} {u v : Fin 67} (hG : G.CliqueFree 4)
    (hDegree : ∀ x, G.degree x ≤ 13) (hH : H.card ≤ 9) (hu : u ∈ H) (hv : v ∈ H)
    (huv : u ≠ v) (hvC : v ∉ C) (hC6 : C.card = 6)
    (hNeighbors : ∀ a ∈ C, Bare G u a) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrades : ((∀ x ∈ H, bareDegree G x ≤ 7) ∧ (C ∩ H).card ≤ 3) ∨
      (H.card ≤ 7 ∧ (∀ x ∈ H, bareDegree G x ≤ 8) ∧ 1 ≤ (C ∩ H).card ∧ (C ∩ H).card ≤ 2))
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ v ∉ I := by
  by_contra hNo
  let K : Finset (Fin 67) := univ \ {u, v}
  have hMax (I : Finset (Fin 67)) (hIK : I ⊆ K) (hI : G.IsIndepSet I) : I.card ≤ 8 := by
    by_contra! hLarge
    obtain ⟨J, hJI, hJ9⟩ := exists_subset_card_eq (show 9 ≤ I.card by omega)
    have hJK := hJI.trans hIK
    refine hNo ⟨J, hI.mono (coe_subset.mpr hJI), hJ9, ?_, ?_⟩
    · exact fun huJ => (mem_sdiff.mp (hJK huJ)).2 (mem_insert_self _ _)
    · exact fun hvJ => (mem_sdiff.mp (hJK hvJ)).2 (mem_insert_of_mem (mem_singleton_self _))
  have hCK : C ⊆ K := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ x, ?_⟩
    rintro hxPair
    rcases mem_insert.mp hxPair with hxU | hxV
    · have hAdj := (hNeighbors x hx).1
      rw [hxU] at hAdj
      exact G.irrefl hAdj
    · exact hvC ((mem_singleton.mp hxV) ▸ hx)
  have hC : G.IsIndepSet C :=
    (bareNeighbors_independent G univ u).mono (coe_subset.mpr fun x hx =>
      mem_filter.mpr ⟨mem_univ x, hNeighbors x hx⟩)
  let O := K \ C
  let t := (C ∩ H).card
  let W := if t = 0 then O else O \ H
  let Wide := t = 1 ∧ 8 ≤ H.card
  let Mixed := t = 2 ∧ H.card = 9
  let V := if Wide ∨ Mixed then O else W
  have hK65 : K.card = 65 := by simp [K, card_sdiff, card_pair huv]
  have hO59 : O.card = 59 := by simp [O, card_sdiff_of_subset hCK, hK65, hC6]
  have hWO : W ⊆ O := by
    dsimp [W]
    split
    · exact Subset.rfl
    · exact sdiff_subset
  have hWV : W ⊆ V := by
    by_cases hWide : Wide ∨ Mixed <;> simp [V, hWide, hWO]
  have hVO : V ⊆ O := by
    by_cases hWide : Wide ∨ Mixed <;> simp [V, hWide, hWO]
  have hWSize : 53 ≤ W.card ∧ (Mixed → 54 ≤ W.card) ∧ (¬ (Wide ∨ Mixed) → 55 ≤ W.card) := by
    by_cases ht : t = 0
    · simp [W, ht, hO59]
    · let L := univ \ H
      have hW : W = L \ C := by
        rw [show W = O \ H by simp [W, ht]]
        ext x
        simp only [O, L, K, mem_sdiff, mem_insert, mem_singleton, mem_univ, true_and]
        constructor
        · exact fun h => ⟨h.2, h.1.2⟩
        · intro h
          refine ⟨⟨?_, h.2⟩, h.1⟩
          rintro (rfl | rfl)
          · exact h.1 hu
          · exact h.1 hv
      have hL : L.card + H.card = 67 := by
        simpa [L] using card_sdiff_add_card_inter (univ : Finset (Fin 67)) H
      have hPart := card_sdiff_add_card_inter L C
      have hInt : L ∩ C = C \ H := by
        ext x
        simp [L, and_comm]
      rw [← hW, hInt] at hPart
      have htPart := card_sdiff_add_card_inter C H
      change (C \ H).card + t = C.card at htPart
      exact ⟨by omega, fun hMix => by
        change t = 2 ∧ H.card = 9 at hMix
        omega, fun hNot => by
        change ¬ ((t = 1 ∧ 8 ≤ H.card) ∨ (t = 2 ∧ H.card = 9)) at hNot
        omega⟩
  have hBlocked {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
      (hJK : J ⊆ K) (hJWidth : (J ∩ H).card ≤ if t = 0 ∨ Wide ∨ Mixed then 3 else t)
      (hKeep : 5 ≤ (C ∩ J).card)
      (hLoss : 6 ≤ (C ∩ J).card + ∑ x ∈ K \ J, (ordinaryContacts G J x - 2)) : False := by
    have hBudget := twice_deleted_independent_eight_contacts hG hDegree huv hJ hJ8 hJK hMax
    have hRetained : (C ∩ J).card ≤ bareContacts G J u := card_le_card (by
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).2, hNeighbors x (mem_inter.mp hx).1⟩)
    have hOrd : bareContacts G J u ≤ ordinaryContacts G J u := card_le_card (by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩)
    have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
      intro hvx
      have hPositive : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hvx⟩⟩
      change ordinaryContacts G J u + ordinaryContacts G J v +
        (∑ x ∈ K \ J, (ordinaryContacts G J x - 2)) ≤ 6 at hBudget
      omega
    have hvJ : v ∉ J := fun h => (mem_sdiff.mp (hJK h)).2 (mem_insert_of_mem (mem_singleton_self _))
    let I := insert v J
    have hI : G.IsIndepSet I := indep_insert_of_misses hJ hMiss
    have hI9 : I.card = 9 := by simp [I, card_insert_of_notMem hvJ, hJ8]
    have huI : u ∉ I := by
      intro h
      rcases mem_insert.mp h with h | huJ
      · exact huv h
      · exact (mem_sdiff.mp (hJK huJ)).2 (mem_insert_self _ _)
    have hContacts : bareContacts G J u ≤ bareContacts G I u := by
      exact card_le_card (filter_subset_filter (Bare G u) (subset_insert v J))
    have hCharge := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hMinimum := hFloor I hI hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hPart := card_sdiff_add_card_inter I H
    have hWidth : (I ∩ H).card ≤ (J ∩ H).card + 1 := by
      have hSub : I ∩ H ⊆ insert v (J ∩ H) := by
        intro x hx
        obtain ⟨hxI, hxH⟩ := mem_inter.mp hx
        rcases mem_insert.mp hxI with rfl | hxJ
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hxJ, hxH⟩)
      exact (card_le_card hSub).trans (card_insert_le _ _)
    rcases hGrades with ⟨hMax7, ht3⟩ | ⟨hH7, hMax8, ht1, ht2⟩
    · have hCap := independent_bare_sum_high_low_cap (I := I) hLow
        (fun x hx => hMax7 x (mem_inter.mp hx).2)
      change t ≤ 3 at ht3
      split at hJWidth <;> omega
    · have hCap := independent_bare_sum_high_low_cap (I := I) hLow
        (fun x hx => hMax8 x (mem_inter.mp hx).2)
      change 1 ≤ t at ht1
      change t ≤ 2 at ht2
      have hNoWide : ¬ (t = 0 ∨ Wide ∨ Mixed) := by
        change ¬ (t = 0 ∨ (t = 1 ∧ 8 ≤ H.card) ∨ (t = 2 ∧ H.card = 9))
        omega
      rw [if_neg hNoWide] at hJWidth
      omega
  have hWidthFromLowNew {J : Finset (Fin 67)} (hJ8 : J.card = 8)
      (hNew : J \ C ⊆ W) (hKeep : 5 ≤ (C ∩ J).card) :
      (J ∩ H).card ≤ if t = 0 ∨ Wide ∨ Mixed then 3 else t := by
      by_cases ht : t = 0
      · rw [if_pos (Or.inl ht)]
        have hSub : J ∩ H ⊆ J \ C := by
          intro x hx
          obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
          refine mem_sdiff.mpr ⟨hxJ, fun hxC => ?_⟩
          have hPos := card_pos.mpr ⟨x, mem_inter.mpr ⟨hxC, hxH⟩⟩
          change 0 < t at hPos
          omega
        have hc := card_le_card hSub
        have hs := card_sdiff_add_card_inter J C
        rw [inter_comm J C] at hs
        omega
      · have hT3 : t ≤ 3 := by
          rcases hGrades with ⟨_, ht3⟩ | ⟨_, _, _, ht2⟩
          · exact ht3
          · exact ht2.trans (by decide)
        have hSub : J ∩ H ⊆ C ∩ H := by
          intro x hx
          obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
          refine mem_inter.mpr ⟨?_, hxH⟩
          by_contra hxC
          have hxW := hNew (mem_sdiff.mpr ⟨hxJ, hxC⟩)
          rw [show W = O \ H by simp [W, ht]] at hxW
          exact (mem_sdiff.mp hxW).2 hxH
        have hWidth : (J ∩ H).card ≤ t := card_le_card hSub
        split <;> omega
  let Hit := W.filter fun x => 0 < ordinaryContacts G C x
  let HitV := V.filter fun x => 0 < ordinaryContacts G C x
  let Miss := V \ HitV
  have hHitW : Hit ⊆ W := filter_subset _ _
  have hHitV : Hit ⊆ HitV := filter_subset_filter _ hWV
  have hUnhit (x : Fin 67) (hx : x ∈ Miss) (a : Fin 67) (ha : a ∈ C) : ¬ G.Adj x a := by
    intro hxa
    have hPositive : 0 < ordinaryContacts G C x := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩⟩
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, hPositive⟩)
  have hMissPair (x y : Fin 67) (hx : x ∈ Miss) (hy : y ∈ Miss) (hxy : x ≠ y)
      (hMixedPair : Mixed → x ∈ W ∨ y ∈ W) : G.Adj x y := by
    by_contra hNonedge
    have hxV := (mem_sdiff.mp hx).1
    have hyV := (mem_sdiff.mp hy).1
    have hxO := mem_sdiff.mp (hVO hxV)
    have hyO := mem_sdiff.mp (hVO hyV)
    let J := insert x (insert y C)
    have hY : G.IsIndepSet (insert y C : Finset (Fin 67)) := indep_insert_of_misses hC (hUnhit y hy)
    have hJ : G.IsIndepSet J := indep_insert_of_misses hY (by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hNonedge
      · exact hUnhit x hx a ha)
    have hxNew : x ∉ insert y C := by simp [hxy, hxO.2]
    have hJ8 : J.card = 8 := by
      rw [show J = insert x (insert y C) by rfl, card_insert_of_notMem hxNew,
        card_insert_of_notMem hyO.2, hC6]
    have hJK : J ⊆ K := insert_subset hxO.1 (insert_subset hyO.1 hCK)
    have hNew : J \ C ⊆ V := by
      intro a ha
      obtain ⟨haJ, haC⟩ := mem_sdiff.mp ha
      rcases mem_insert.mp haJ with rfl | haY
      · exact hxV
      · rcases mem_insert.mp haY with rfl | haOld
        · exact hyV
        · exact (haC haOld).elim
    have hKeep : (C ∩ J).card = 6 := by
      have hSub : C ⊆ J := (subset_insert y C).trans (subset_insert x (insert y C))
      rw [inter_eq_left.mpr hSub, hC6]
    have hWidth : (J ∩ H).card ≤ if t = 0 ∨ Wide ∨ Mixed then 3 else t := by
      by_cases hWide : Wide ∨ Mixed
      · rw [if_pos (Or.inr hWide)]
        have hSub : J ∩ H ⊆ insert x (insert y (C ∩ H)) := by
          intro v hv
          obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
          rcases mem_insert.mp hvJ with rfl | hvJ
          · exact mem_insert_self _ _
          · rcases mem_insert.mp hvJ with rfl | hvC
            · exact mem_insert_of_mem (mem_insert_self _ _)
            · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hvC, hvH⟩))
        have hCard := card_le_card hSub
        have hInsert1 := card_insert_le x (insert y (C ∩ H))
        have hInsert2 := card_insert_le y (C ∩ H)
        rcases hWide with hw | hm
        · have ht1 : (C ∩ H).card = 1 := hw.1
          omega
        · have ht2 : (C ∩ H).card = 2 := hm.1
          have hWLow (a : Fin 67) (ha : a ∈ W) : a ∉ H := by
            have ht : t ≠ 0 := by change t = 2 ∧ H.card = 9 at hm; omega
            rw [show W = O \ H by simp [W, ht]] at ha
            exact (mem_sdiff.mp ha).2
          have hSmall : (J ∩ H).card ≤ (C ∩ H).card + 1 := by
            rcases hMixedPair hm with hX | hY
            · have hSub : J ∩ H ⊆ insert y (C ∩ H) := by
                intro a ha
                obtain ⟨haJ, haH⟩ := mem_inter.mp ha
                rcases mem_insert.mp haJ with rfl | haJ
                · exact (hWLow _ hX haH).elim
                · rcases mem_insert.mp haJ with rfl | haC
                  · exact mem_insert_self _ _
                  · exact mem_insert_of_mem (mem_inter.mpr ⟨haC, haH⟩)
              exact (card_le_card hSub).trans (card_insert_le _ _)
            · have hSub : J ∩ H ⊆ insert x (C ∩ H) := by
                intro a ha
                obtain ⟨haJ, haH⟩ := mem_inter.mp ha
                rcases mem_insert.mp haJ with rfl | haJ
                · exact mem_insert_self _ _
                · rcases mem_insert.mp haJ with rfl | haC
                  · exact (hWLow _ hY haH).elim
                  · exact mem_insert_of_mem (mem_inter.mpr ⟨haC, haH⟩)
              exact (card_le_card hSub).trans (card_insert_le _ _)
          omega
      · have hV : V = W := by simp [V, hWide]
        exact hWidthFromLowNew hJ8 (hV ▸ hNew) (by omega)
    exact hBlocked hJ hJ8 hJK hWidth (by omega) (by omega)
  have hCliqueCap (S : Finset (Fin 67)) (hS : G.IsClique (S : Set (Fin 67))) : S.card ≤ 3 := by
    by_contra! hBig
    obtain ⟨T, hTS, hT4⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
    exact hG T ⟨hS.subset (coe_subset.mpr hTS), hT4⟩
  have hWideMiss : W \ Hit ⊆ Miss := by
    intro x hx
    obtain ⟨hxW, hxNot⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨hWV hxW, fun hxHit => ?_⟩
    exact hxNot (mem_filter.mpr ⟨hxW, (mem_filter.mp hxHit).2⟩)
  have hDominated : 103 ≤ Hit.card + HitV.card := by
    have hCount := card_sdiff_add_card_inter W Hit
    rw [inter_eq_right.mpr hHitW] at hCount
    by_cases hMixed : Mixed
    · have hLowClique : G.IsClique ((W \ Hit : Finset (Fin 67)) : Set (Fin 67)) := by
        intro x hx y hy hxy
        exact hMissPair x y (hWideMiss hx) (hWideMiss hy) hxy
          (fun _ => Or.inl (mem_sdiff.mp hx).1)
      have hLowMiss := hCliqueCap (W \ Hit) hLowClique
      have hLarge := hWSize.2.1 hMixed
      have hMore := card_le_card hHitV
      by_cases hSmall : (W \ Hit).card ≤ 2
      · omega
      · have hThree : (W \ Hit).card = 3 := by omega
        have hMissSub : Miss ⊆ W \ Hit := by
          intro x hx
          by_contra hxOutside
          have hTwice : G.IsClique ((insert x (W \ Hit) : Finset (Fin 67)) : Set (Fin 67)) := by
            rw [coe_insert]
            refine hLowClique.insert fun b hb hxb => ?_
            exact hMissPair x b hx (hWideMiss hb) hxb (fun _ => Or.inr (mem_sdiff.mp hb).1)
          exact hG _ ⟨hTwice, by rw [card_insert_of_notMem hxOutside, hThree]⟩
        have hMiss3 := (card_le_card hMissSub).trans hLowMiss
        have hV : V.card = 59 := by simp [V, hMixed, hO59]
        have hDom := card_sdiff_add_card_inter V HitV
        rw [inter_eq_right.mpr (filter_subset _ _), hV] at hDom
        change Miss.card + HitV.card = 59 at hDom
        omega
    have hMissClique : G.IsClique (Miss : Set (Fin 67)) := by
      intro x hx y hy hxy
      exact hMissPair x y hx hy hxy (fun hm => (hMixed hm).elim)
    have hMiss3 := hCliqueCap Miss hMissClique
    have hLowMiss := (card_le_card hWideMiss).trans hMiss3
    by_cases hWide : Wide
    · have hV : V.card = 59 := by simp [V, hWide, hO59]
      have hDom := card_sdiff_add_card_inter V HitV
      rw [inter_eq_right.mpr (filter_subset _ _), hV] at hDom
      change Miss.card + HitV.card = 59 at hDom
      have := hWSize.1
      omega
    · have hV : V = W := by simp [V, hWide, hMixed]
      have hHitEq : HitV = Hit := by simp only [HitV, Hit, hV]
      rw [hHitEq]
      have := hWSize.2.2 (not_or_intro hWide hMixed)
      omega
  have hFiberCap (a : Fin 67) (ha : a ∈ C) : (fiber G C Hit a).card ≤ 5 := by
    let F := fiber G C Hit a
    have hFOut (x : Fin 67) (hx : x ∈ F) : x ∈ W ∧ x ∉ C := by
      have hxW := hHitW (mem_filter.mp hx).1
      exact ⟨hxW, (mem_sdiff.mp (hWO hxW)).2⟩
    have hFPrivate (x : Fin 67) (hx : x ∈ F) : OrdinaryPrivateAt G C a x :=
      fiber_private hx (hFOut x hx).2
    have hTriangle : G.CliqueFreeOn (F : Set (Fin 67)) 3 := by
      intro S hS hTri
      exact hG _ (hTri.insert (a := a) fun x hx => (hFPrivate x (hS hx)).2.1.symm)
    have hSmall (S : Finset (Fin 67)) (hSF : S ⊆ F) (hS : G.IsIndepSet S) : S.card ≤ 2 := by
      by_contra! hBig
      obtain ⟨T, hTS, hT3⟩ := exists_subset_card_eq (show 3 ≤ S.card by omega)
      have hTF := hTS.trans hSF
      have hT := hS.mono (coe_subset.mpr hTS)
      let A := C.erase a
      let J := A ∪ T
      have hA : G.IsIndepSet A := hC.mono (coe_subset.mpr (erase_subset a C))
      have hCross (x : Fin 67) (hx : x ∈ A) (y : Fin 67) (hy : y ∈ T) : ¬ G.Adj y x :=
        (hFPrivate y (hTF hy)).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)
      have hJ : G.IsIndepSet J := by
        intro x hx y hy hxy hEdge
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact hA hx hy hxy hEdge
        · exact hCross x hx y hy hEdge.symm
        · exact hCross y hy x hx hEdge
        · exact hT hx hy hxy hEdge
      have hDis : Disjoint A T := Finset.disjoint_left.mpr fun _ hx hy =>
        (hFOut _ (hTF hy)).2 (mem_of_mem_erase hx)
      have hJ8 : J.card = 8 := by simp [J, A, card_union_of_disjoint hDis, card_erase_of_mem ha, hC6, hT3]
      have hJK : J ⊆ K := union_subset ((erase_subset a C).trans hCK) (fun x hx =>
        (mem_sdiff.mp (hWO (hFOut x (hTF hx)).1)).1)
      have hNew : J \ C ⊆ W := by
        intro x hx
        obtain ⟨hxJ, hxC⟩ := mem_sdiff.mp hx
        rcases mem_union.mp hxJ with hxA | hxT
        · exact (hxC (mem_of_mem_erase hxA)).elim
        · exact (hFOut x (hTF hxT)).1
      have haJ : a ∉ J := by
        intro haJ
        rcases mem_union.mp haJ with haA | haT
        · exact notMem_erase a C haA
        · exact (hFOut a (hTF haT)).2 ha
      have hRetained : 5 ≤ (C ∩ J).card := by
        have hSub : A ⊆ C ∩ J := fun x hx => mem_inter.mpr ⟨mem_of_mem_erase hx, mem_union_left T hx⟩
        have h := card_le_card hSub
        rw [show A.card = 5 by simp [A, card_erase_of_mem ha, hC6]] at h
        exact h
      have hContact : 3 ≤ ordinaryContacts G J a := by
        have hSub : T ⊆ J.filter (G.Adj a) := fun x hx =>
          mem_filter.mpr ⟨mem_union_right A hx, (hFPrivate x (hTF hx)).2.1.symm⟩
        simpa [hT3] using card_le_card hSub
      have hExcess := single_le_sum (s := K \ J) (f := fun x => ordinaryContacts G J x - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hCK ha, haJ⟩)
      exact hBlocked hJ hJ8 hJK (hWidthFromLowNew hJ8 hNew hRetained) hRetained (by omega)
    exact triangleFree_independentTwo_card_le_five hTriangle hSmall
  have hPrivate : (oneContact G C Hit).card ≤ 30 := by
    rw [← sum_fiber_sizes]
    simpa [hC6] using (sum_le_sum (s := C) hFiberCap)
  have hEach (x : Fin 67) (hx : x ∈ Hit) :
      2 ≤ ordinaryContacts G C x + (if ordinaryContacts G C x = 1 then 1 else 0) := by
    have hPositive : 0 < ordinaryContacts G C x := (mem_filter.mp hx).2
    split <;> omega
  have hTotal := sum_le_sum (s := Hit) hEach
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter, mul_one] at hTotal
  change Hit.card * 2 ≤ (∑ x ∈ Hit, ordinaryContacts G C x) + (oneContact G C Hit).card at hTotal
  have hDegreeCap (a : Fin 67) (ha : a ∈ C) : ordinaryContacts G HitV a ≤ 12 := by
    have hNu : u ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr (hNeighbors a ha).1.symm
    have hSub : HitV.filter (G.Adj a) ⊆ (G.neighborFinset a).erase u := by
      intro x hx
      obtain ⟨hxHit, hax⟩ := mem_filter.mp hx
      have hxK := (mem_sdiff.mp (hVO (mem_filter.mp hxHit).1)).1
      refine mem_erase.mpr ⟨?_, (G.mem_neighborFinset _ _).mpr hax⟩
      intro heq
      exact (mem_sdiff.mp hxK).2 (heq.symm ▸ mem_insert_self _ _)
    have hBound := card_le_card hSub
    rw [card_erase_of_mem hNu, G.card_neighborFinset_eq_degree] at hBound
    change (HitV.filter (G.Adj a)).card ≤ 12
    have := hDegree a
    omega
  have hCap : (∑ a ∈ C, ordinaryContacts G HitV a) ≤ 72 := by
    simpa [hC6] using (sum_le_sum (s := C) hDegreeCap)
  have hCross : (∑ x ∈ HitV, ordinaryContacts G C x) = ∑ a ∈ C, ordinaryContacts G HitV a :=
    sum_induced_cross_contacts_comm C HitV
  have hExtra : (HitV \ Hit).card ≤ ∑ x ∈ HitV \ Hit, ordinaryContacts G C x := by
    simpa using (sum_le_sum (s := HitV \ Hit) fun x hx =>
      Nat.succ_le_of_lt (show 0 < ordinaryContacts G C x from (mem_filter.mp (mem_sdiff.mp hx).1).2))
  have hSplit := sum_sdiff (f := ordinaryContacts G C) hHitV
  have hCount := card_sdiff_add_card_inter HitV Hit
  rw [inter_eq_right.mpr hHitV] at hCount
  omega

#print axioms nine_or_fewer_high_pair_avoidable_from_six_bare_neighbors

open Classical in
theorem high_pair_avoidable_from_six_bare_neighbors {G : SimpleGraph (Fin 67)}
    {H C : Finset (Fin 67)} {u v : Fin 67} (hG : G.CliqueFree 4)
    (hDegree : ∀ x, G.degree x ≤ 13) (hH : H.card ≤ 8) (hu : u ∈ H) (hv : v ∈ H)
    (huv : u ≠ v) (hvC : v ∉ C) (hC6 : C.card = 6)
    (hNeighbors : ∀ a ∈ C, Bare G u a) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrades : ((∀ x ∈ H, bareDegree G x ≤ 7) ∧ (C ∩ H).card ≤ 3) ∨
      (H.card ≤ 7 ∧ (∀ x ∈ H, bareDegree G x ≤ 8) ∧ 1 ≤ (C ∩ H).card ∧ (C ∩ H).card ≤ 2))
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ v ∉ I :=
  nine_or_fewer_high_pair_avoidable_from_six_bare_neighbors hG hDegree (by omega) hu hv huv hvC
    hC6 hNeighbors hLow hGrades hFloor

open Classical in
theorem seven_high_pair_avoidable_from_six_bare_neighbors {G : SimpleGraph (Fin 67)}
    {H C : Finset (Fin 67)} {u v : Fin 67} (hG : G.CliqueFree 4)
    (hDegree : ∀ x, G.degree x ≤ 13) (hH : H.card = 7) (hu : u ∈ H) (hv : v ∈ H)
    (huv : u ≠ v) (hNoBare : ¬ Bare G u v) (hC6 : C.card = 6)
    (hNeighbors : ∀ a ∈ C, Bare G u a) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrades : ((∀ x ∈ H, bareDegree G x ≤ 7) ∧ (C ∩ H).card ≤ 3) ∨
      ((∀ x ∈ H, bareDegree G x ≤ 8) ∧ 1 ≤ (C ∩ H).card ∧ (C ∩ H).card ≤ 2))
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ v ∉ I :=
  high_pair_avoidable_from_six_bare_neighbors hG hDegree (by omega) hu hv huv
    (fun hvC => hNoBare (hNeighbors v hvC)) hC6 hNeighbors hLow
    (hGrades.imp id (fun h => ⟨hH.le, h⟩)) hFloor

#print axioms seven_high_pair_avoidable_from_six_bare_neighbors

end Erdos151.Order67
