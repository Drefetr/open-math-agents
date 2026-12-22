import Order67ThirteenHighTwelveNoEightNoNineSevenNoT

/-! A low independent eight-set retaining six spokes of a high vertex is
nonlocal, by comparing its private outsiders with the ordinary degree budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows)
open AtMostFiveHigh (spokes ordinaryContacts)

open Classical in
theorem rank_twelve_no_eight_noA_low_eight_not_local
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hI : G.IsIndepSet I) (hI8 : I.card = 8)
    (hILow : I ⊆ lows H) (hvH : v ∈ H)
    (hRet : 6 ≤ bareContacts G I v) : ¬ OrdinaryLocal G I := by
  intro hLocal
  let P := (univ \ I).filter (fun x => ordinaryContacts G I x = 1)
  have hUpper : P.card ≤ 16 := by
    have h := ordinary_private_budget_of_local ctx.fourFree hLocal
      (P := (∅ : Finset (Fin 67))) (empty_subset _) (by simp)
    have hh : P.card ≤ 2 * I.card := by
      simpa [P, ordinaryContacts] using h
    rw [hI8] at hh
    norm_num at hh
    exact hh
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using ctx.no14 (G.neighborFinset x)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree x)
  have hDegSum : (∑ x ∈ I, G.degree x) ≤ 104 := by
    have h := sum_le_sum (s := I) (fun x hx => hDegree x)
    rw [sum_const, smul_eq_mul, hI8] at h
    simpa using h
  have hvOut : v ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, fun hvI =>
    (mem_sdiff.mp (hILow hvI)).2 hvH⟩
  have hBareToOrd : bareContacts G I v ≤ ordinaryContacts G I v := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
  have hVContact : 6 ≤ ordinaryContacts G I v := hRet.trans hBareToOrd
  have hExcess : 4 ≤
      ∑ x ∈ univ \ I, (ordinaryContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I)
      (f := fun x => ordinaryContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) hvOut
    change ordinaryContacts G I v - 2 ≤ _ at h
    omega
  have hPrivate := ordinary_private_card_add_degree_sum hI hLocal.1
  change (∑ x ∈ I, G.degree x) + P.card =
      2 * (67 - I.card) + ∑ x ∈ univ \ I, (ordinaryContacts G I x - 2) at hPrivate
  omega

#print axioms rank_twelve_no_eight_noA_low_eight_not_local

/-! Domination and high incidence force a private low fiber to contain a
nonadjacent pair. Swapping its anchor for that pair gives the desired low eight. -/
open Classical in
theorem rank_twelve_no_eight_noA_c7_private_low_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7)
    (hDom : ∀ x ∈ lows H \ (lows H).filter (Bare G v),
      ∃ a ∈ (lows H).filter (Bare G v), G.Adj x a)
    (hCut : 16 ≤ ∑ w ∈ H,
      (((lows H).filter (Bare G v)).filter (G.Adj w)).card) :
    ∃ B : Finset (Fin 67), G.IsIndepSet B ∧ B ⊆ lows H ∧ B.card = 8 ∧
      (B ∩ H).card = 0 ∧ 6 ≤ bareContacts G (B \ H) v ∧ ¬ OrdinaryLocal G B := by
  let C := (lows H).filter (Bare G v)
  let L := lows H \ C
  let P := L.filter (fun x => ordinaryContacts G C x = 1)
  have hC7 : C.card = 7 := by
    change bareContacts G (lows H) v = 7 at hv7
    simpa [C, bareContacts] using hv7
  have hCLow : C ⊆ lows H := filter_subset _ _
  have hCInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) v
  have hLCard : L.card = 47 := by
    have hLow : (lows H).card = 54 := by
      rw [lows, card_sdiff_of_subset (subset_univ _), card_univ, hH]
      norm_num
    have h := card_sdiff_of_subset hCLow
    simpa [L, hLow, hC7] using h
  have hDomLow : ∀ x ∈ L, 0 < ordinaryContacts G C x := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := hDom x hx
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩⟩
  have hP : AtMostFiveHigh.oneContact G C L = P := by
    ext x
    simp [P, L, AtMostFiveHigh.oneContact, ordinaryContacts]
  have hLowIncidence :
      2 * L.card ≤ (∑ a ∈ C, ordinaryContacts G (lows H) a) + P.card := by
    have hDomFull : ∀ x ∈ lows H \ C, 0 < ordinaryContacts G C x := by
      intro x hx
      exact hDomLow x (by simpa [L] using hx)
    have h := AtMostFiveHigh.induced_incidence_bound hCInd hCLow hDomFull
    simpa [L, hP, card_sdiff_of_subset hCLow] using h
  have hDegreeSum : (∑ a ∈ C, G.degree a) ≤ 91 := by
    have h := sum_le_sum (s := C) (fun a ha => by
      simpa using ctx.no14 (G.neighborFinset a)
        (Erdos151.Pack_Clique151Pivot_good_neighborhood G ctx.fourFree a))
    rw [sum_const, smul_eq_mul, hC7] at h
    simpa using h
  have hTotalContacts :
      (∑ a ∈ C, ordinaryContacts G (lows H) a) +
        (∑ a ∈ C, ordinaryContacts G H a) ≤ 91 := by
    have hPart : (∑ a ∈ C, G.degree a) =
        (∑ a ∈ C, ordinaryContacts G (lows H) a) +
        (∑ a ∈ C, ordinaryContacts G H a) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      exact (ordinary_degree_high_low_partition G H a).symm
    omega
  have hCutEq :
      (∑ w ∈ H, (((lows H).filter (Bare G v)).filter (G.Adj w)).card) =
        ∑ a ∈ C, ordinaryContacts G H a := by
    calc
      _ = ∑ w ∈ H, (C.filter (G.Adj w)).card := by rfl
      _ = ∑ w ∈ H, (C.bipartiteBelow G.Adj w).card := by
        apply sum_congr rfl
        intro w hw
        congr 1
        ext a
        simp [mem_bipartiteBelow, G.adj_comm a w]
      _ = ∑ a ∈ C, (H.bipartiteAbove G.Adj a).card := by
        rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj]
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        simp [ordinaryContacts, bipartiteAbove]
  have hCut' : 16 ≤ ∑ a ∈ C, ordinaryContacts G H a := hCut.trans_eq hCutEq
  have hCliqueFail : ¬ ∀ a ∈ C, G.IsClique (AtMostFiveHigh.fiber G C L a : Set (Fin 67)) := by
    intro hCliques
    have hFiberCard (a : Fin 67) (ha : a ∈ C) :
        (AtMostFiveHigh.fiber G C L a).card ≤ 2 :=
      AtMostFiveHigh.fiber_card_le_two ctx.fourFree (hCliques a ha)
    have hPrivateSum := AtMostFiveHigh.sum_fiber_sizes G C L
    have hPLe : P.card ≤ ∑ a ∈ C, (AtMostFiveHigh.fiber G C L a).card := by
      calc
        P.card = (AtMostFiveHigh.oneContact G C L).card := by rw [hP]
        _ = _ := hPrivateSum.symm
        _ ≤ _ := le_rfl
    have hPrivateLe14 : P.card ≤ 14 := by
      calc
        _ ≤ ∑ a ∈ C, (AtMostFiveHigh.fiber G C L a).card := hPLe
        _ ≤ ∑ _a ∈ C, (2 : ℕ) := sum_le_sum hFiberCard
        _ = 14 := by simp [hC7]
    have hLowContacts : 80 ≤ ∑ a ∈ C, ordinaryContacts G (lows H) a := by
      rw [hLCard] at hLowIncidence
      omega
    omega
  obtain ⟨a, haC, hNotClique⟩ :
      ∃ a ∈ C, ¬ G.IsClique (AtMostFiveHigh.fiber G C L a : Set (Fin 67)) := by
    by_contra! h
    exact hCliqueFail h
  have hPair : ∃ x ∈ AtMostFiveHigh.fiber G C L a, ∃ y ∈ AtMostFiveHigh.fiber G C L a,
      x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! h
    exact hNotClique (fun x hx y hy hxy => h x hx y hy hxy)
  obtain ⟨x, hx, y, hy, hxy, hNoAdj⟩ := hPair
  have hxL : x ∈ L := (mem_filter.mp hx).1
  have hyL : y ∈ L := (mem_filter.mp hy).1
  let B := insert x (insert y (C.erase a))
  have hxPriv := AtMostFiveHigh.fiber_private hx (fun hxC =>
    (mem_sdiff.mp (mem_filter.mp hx).1).2 hxC)
  have hyPriv := AtMostFiveHigh.fiber_private hy (fun hyC =>
    (mem_sdiff.mp (mem_filter.mp hy).1).2 hyC)
  have hBInd : G.IsIndepSet B :=
    (AtMostFiveHigh.swap_two hCInd haC hxPriv hyPriv hxy hNoAdj).1
  have hBCard : B.card = 8 := by
    have hxNot : x ∉ insert y (C.erase a) := by
      simp only [mem_insert, mem_erase]
      intro h
      rcases h with h | ⟨_, h⟩
      · exact hxy h
      · exact (mem_sdiff.mp (mem_filter.mp hx).1).2 h
    rw [show B = insert x (insert y (C.erase a)) by rfl,
      card_insert_of_notMem hxNot,
      card_insert_of_notMem (by
        intro hyerase
        exact (mem_sdiff.mp (mem_filter.mp hy).1).2 (mem_of_mem_erase hyerase)),
      card_erase_of_mem haC, hC7]
  have hBL : B ⊆ lows H := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact (mem_sdiff.mp hxL).1
    rcases mem_insert.mp hz with rfl | hz
    · exact (mem_sdiff.mp hyL).1
    · exact hCLow (mem_of_mem_erase hz)
  have hBWidth : (B ∩ H).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (mem_sdiff.mp (hBL (mem_inter.mp hz).1)).2 (mem_inter.mp hz).2
  have hRet : 6 ≤ bareContacts G (B \ H) v := by
    have hSub : C.erase a ⊆ (B \ H).filter (Bare G v) := by
      intro z hz
      have hzC := mem_of_mem_erase hz
      have hzB : z ∈ B := mem_insert_of_mem (mem_insert_of_mem hz)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzB, (mem_sdiff.mp (hBL hzB)).2⟩,
        (mem_filter.mp hzC).2⟩
    have h := card_le_card hSub
    have hD6 : (C.erase a).card = 6 := by rw [card_erase_of_mem haC, hC7]
    rw [hD6] at h
    change 6 ≤ bareContacts G (B \ H) v
    exact h
  have hRetB : 6 ≤ bareContacts G B v := by
    have hSub : C.erase a ⊆ B.filter (Bare G v) := by
      intro z hz
      have hzC := mem_of_mem_erase hz
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),
        (mem_filter.mp hzC).2⟩
    have hD6 : (C.erase a).card = 6 := by rw [card_erase_of_mem haC, hC7]
    have h := card_le_card hSub
    rw [hD6] at h
    change 6 ≤ bareContacts G B v
    exact h
  have hNotLocal := rank_twelve_no_eight_noA_low_eight_not_local ctx hBInd hBCard hBL hvH hRetB
  exact ⟨B, hBInd, hBL, hBCard, hBWidth, hRet, hNotLocal⟩

#print axioms rank_twelve_no_eight_noA_c7_private_low_eight
end Erdos151.Order67
