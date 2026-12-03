import Order67GraphTerminalOverlap

/-! Ambient terminal ranks from a bare ten with four old high anchors. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- If all selected highs have grade at most nine, except possibly one
specified high of grade at most ten, their grade sum is at most nine per
high plus one. The exception need not actually be selected. -/
theorem sole_ten_selected_high_grade_sum {n : Nat} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n)) (exception : Fin n)
    (hOther : ∀ x ∈ S, x ≠ exception → bareDegree G x ≤ 9)
    (hException : ∀ x ∈ S, x = exception → bareDegree G x ≤ 10) :
    (∑ x ∈ S, bareDegree G x) ≤ 9 * S.card + 1 := by
  have hPoint (x : Fin n) (hx : x ∈ S) :
      bareDegree G x ≤ 9 + if x = exception then 1 else 0 := by
    by_cases h : x = exception
    · simpa [h] using hException x hx h
    · simp [h, hOther x hx h]
  have hSum := sum_le_sum hPoint
  simp only [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul] at hSum
  by_cases he : exception ∈ S <;> simp [he] at hSum <;> omega

open Classical in
/-- A local terminal at X, XI or XII, grown by at most two ordinary
enlargements from a bare ten with four old high anchors, must be a full
width-eight XII. The chosen-high grade sum may include one unit above nine
per high, allowing a sole grade-ten exception. The floor input is 63, 74,
or 84 according to the number of moves. -/
theorem sole_ten_bare_ten_terminal_full_width {n : Nat} {G : SimpleGraph (Fin n)}
    {I K H : Finset (Fin n)} {source : Fin n} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m) (hMoves : m ≤ 2)
    (hOldCard : I.card = 10) (hOldHigh : (I ∩ H).card = 4)
    (hOldBare : ∀ z ∈ I, Bare G source z)
    (hSourceHigh : source ∈ H) (hSourceOut : source ∉ K)
    (hIndependent : G.IsIndepSet K)
    (hFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ x ∈ univ \ K, min (bareContacts G K x) 2)
    (hHighSum : (∑ x ∈ K ∩ H, bareDegree G x) ≤ 9 * (K ∩ H).card + 1)
    (hLow : ∀ x ∈ K \ H, bareDegree G x ≤ 5) :
    m = 2 ∧ (K ∩ H).card = 8 ∧ I ∩ H ⊆ K ∧
      (I \ K).card = 2 ∧ K \ I ⊆ H := by
  have hBounds := enlargement_chain_bounds hChain.toEnlargementChain
  have hHigh := enlargement_chain_high_count (H := H) hChain.toEnlargementChain
  have hRetained : I ∩ K ⊆ K.filter (Bare G source) := by
    intro x hx
    obtain ⟨hxI, hxK⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hxK, hOldBare x hxI⟩
  have hCenter : (I ∩ K).card ≤ bareContacts G K source := card_le_card hRetained
  have hPartition := card_sdiff_add_card_inter I K
  have hHighLow := card_inter_add_card_sdiff K H
  have hLowSum : (∑ x ∈ K \ H, bareDegree G x) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun x hx => hLow x hx) :
      (∑ x ∈ K \ H, bareDegree G x) ≤ ∑ _ ∈ K \ H, 5)
  have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hRaw : (∑ x ∈ K, bareDegree G x) ≤ 5 * K.card + 4 * (K ∩ H).card + 1 := by
    omega
  have hEffective := terminal_floor_add_excess_le_bare_degree_sum
    (H := H) (mark := source) (floor := if m = 0 then 63 else if m = 1 then 74 else 84)
    hIndependent hSourceHigh hSourceOut hFloor
  have hm : m = 2 := by
    by_cases hZero : m = 0
    · simp [hZero] at hEffective
      omega
    · by_cases hOne : m = 1
      · simp [hOne] at hEffective
        omega
      · omega
  have hw : (K ∩ H).card = 8 := by
    simp [hm] at hEffective
    omega
  have hFull : (K ∩ H).card = (I ∩ H).card + 2 * m := by omega
  obtain ⟨hKeep, hRemoved, hAdded⟩ :=
    enlargement_chain_of_full_high_gain hChain.toEnlargementChain hFull
  exact ⟨hm, hw, hKeep, by omega, hAdded⟩

open Classical in
/-- If fewer than four high vertices outside the old bare ten are
available to a proposed terminal, the saturated width-eight conclusion is
impossible. The graph bridge supplies the containment in `available`. -/
theorem sole_ten_bare_ten_terminal_availability_contradiction
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H available : Finset (Fin n)}
    {source : Fin n} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m) (hMoves : m ≤ 2)
    (hOldCard : I.card = 10) (hOldHigh : (I ∩ H).card = 4)
    (hOldBare : ∀ z ∈ I, Bare G source z)
    (hSourceHigh : source ∈ H) (hSourceOut : source ∉ K)
    (hIndependent : G.IsIndepSet K)
    (hFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ x ∈ univ \ K, min (bareContacts G K x) 2)
    (hHighSum : (∑ x ∈ K ∩ H, bareDegree G x) ≤ 9 * (K ∩ H).card + 1)
    (hLow : ∀ x ∈ K \ H, bareDegree G x ≤ 5)
    (hAvailable : (K ∩ H) \ I ⊆ available) (hSmall : available.card ≤ 3) : False := by
  obtain ⟨hm, hw, hKeep, _, _⟩ :=
    sole_ten_bare_ten_terminal_full_width hChain hMoves hOldCard hOldHigh hOldBare
      hSourceHigh hSourceOut hIndependent hFloor hHighSum hLow
  have hOldSub : I ∩ H ⊆ K ∩ H := fun _ hx => mem_inter.mpr ⟨hKeep hx, (mem_inter.mp hx).2⟩
  have hCard := card_sdiff_add_card_eq_card hOldSub
  have hDiff : (K ∩ H) \ (I ∩ H) = (K ∩ H) \ I := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hDiff, hw, hOldHigh] at hCard
  have hBound := card_le_card hAvailable
  omega

open Classical in
/-- A graph-to-row version of the availability obstruction. Every high
outside the old set and the small allowed set has an ordinary edge to an
old high anchor, so it cannot enter an independent full-width terminal. -/
theorem sole_ten_bare_ten_blocked_terminal_contradiction
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H available : Finset (Fin n)}
    {source exception : Fin n} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m) (hMoves : m ≤ 2)
    (hOldCard : I.card = 10) (hOldHigh : (I ∩ H).card = 4)
    (hOldBare : ∀ z ∈ I, Bare G source z)
    (hSourceHigh : source ∈ H) (hSourceOut : source ∉ K)
    (hIndependent : G.IsIndepSet K)
    (hFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ x ∈ univ \ K, min (bareContacts G K x) 2)
    (hOther : ∀ x ∈ K ∩ H, x ≠ exception → bareDegree G x ≤ 9)
    (hException : ∀ x ∈ K ∩ H, x = exception → bareDegree G x ≤ 10)
    (hLow : ∀ x ∈ K \ H, bareDegree G x ≤ 5)
    (hBlocked : ∀ x ∈ H \ I, x ∉ available →
      ∃ y ∈ I ∩ H, G.Adj x y)
    (hSmall : available.card ≤ 3) : False := by
  have hHighSum := sole_ten_selected_high_grade_sum (G := G) (K ∩ H) exception hOther hException
  have hFull := sole_ten_bare_ten_terminal_full_width hChain hMoves hOldCard hOldHigh
    hOldBare hSourceHigh hSourceOut hIndependent hFloor hHighSum hLow
  have hKeep := hFull.2.2.1
  have hAvailable : (K ∩ H) \ I ⊆ available := by
    intro x hx
    obtain ⟨hxKH, hxI⟩ := mem_sdiff.mp hx
    obtain ⟨hxK, hxH⟩ := mem_inter.mp hxKH
    by_contra hxAvailable
    obtain ⟨y, hyOld, hxy⟩ := hBlocked x (mem_sdiff.mpr ⟨hxH, hxI⟩) hxAvailable
    exact hIndependent hxK (hKeep hyOld) hxy.ne hxy
  exact sole_ten_bare_ten_terminal_availability_contradiction hChain hMoves hOldCard hOldHigh
    hOldBare hSourceHigh hSourceOut hIndependent hFloor hHighSum hLow hAvailable hSmall

open Classical in
/-- An ordinary terminal grown from a bare ten is impossible if its four
old high anchors have total grade at most 33 and all other selected highs
have grade at most nine. The full-width theorem forces those four old highs
to remain and adds four new highs, so their grade sum is at most 69; the
retained center contacts and XII floor require at least 70. -/
theorem sole_ten_bare_ten_old_grade_contradiction
    {n : Nat} {G : SimpleGraph (Fin n)} {I K H : Finset (Fin n)}
    {source : Fin n} {m : Nat}
    (hChain : OrdinaryEnlargementChain G I K m) (hMoves : m ≤ 2)
    (hOldCard : I.card = 10) (hOldHigh : (I ∩ H).card = 4)
    (hOldBare : ∀ z ∈ I, Bare G source z)
    (hSourceHigh : source ∈ H) (hSourceOut : source ∉ K)
    (hIndependent : G.IsIndepSet K)
    (hFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ x ∈ univ \ K, min (bareContacts G K x) 2)
    (hHigh : ∀ x ∈ K ∩ H, bareDegree G x ≤ 9)
    (hLow : ∀ x ∈ K \ H, bareDegree G x ≤ 5)
    (hOldGrade : (∑ x ∈ I ∩ H, bareDegree G x) ≤ 33) : False := by
  have hHighSum : (∑ x ∈ K ∩ H, bareDegree G x) ≤ 9 * (K ∩ H).card + 1 := by
    have hh := sum_le_sum (fun x hx => hHigh x hx)
    have hNine : (∑ _ ∈ K ∩ H, (9 : Nat)) = 9 * (K ∩ H).card := by
      simp [Nat.mul_comm]
    rw [hNine] at hh
    omega
  obtain ⟨hm, hWidth, hKeep, _, _⟩ :=
    sole_ten_bare_ten_terminal_full_width hChain hMoves hOldCard hOldHigh hOldBare
      hSourceHigh hSourceOut hIndependent hFloor hHighSum hLow
  have hBounds := enlargement_chain_bounds hChain.toEnlargementChain
  have hRetained : I ∩ K ⊆ K.filter (Bare G source) := by
    intro x hx
    obtain ⟨hxI, hxK⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hxK, hOldBare x hxI⟩
  have hCenter : (I ∩ K).card ≤ bareContacts G K source := card_le_card hRetained
  have hOldPartition := card_sdiff_add_card_inter I K
  have hHighLow := card_inter_add_card_sdiff K H
  have hOldSub : I ∩ H ⊆ K ∩ H := fun _ hx => mem_inter.mpr ⟨hKeep hx, (mem_inter.mp hx).2⟩
  have hNewCard := card_sdiff_add_card_eq_card hOldSub
  have hNewGrade : (∑ x ∈ (K ∩ H) \ (I ∩ H), bareDegree G x) ≤
      9 * ((K ∩ H) \ (I ∩ H)).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (fun x hx => hHigh x (mem_sdiff.mp hx).1) :
        (∑ x ∈ (K ∩ H) \ (I ∩ H), bareDegree G x) ≤
          ∑ _ ∈ (K ∩ H) \ (I ∩ H), 9)
  have hHighSplit := sum_sdiff (f := bareDegree G) hOldSub
  have hLowSum : (∑ x ∈ K \ H, bareDegree G x) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (fun x hx => hLow x hx) :
      (∑ x ∈ K \ H, bareDegree G x) ≤ ∑ _ ∈ K \ H, 5)
  have hRawSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawSplit
  have hEffective := terminal_floor_add_excess_le_bare_degree_sum
    (H := H) (mark := source) (floor := 84) hIndependent hSourceHigh hSourceOut
    (by simpa [hm] using hFloor)
  omega

/-- The saved zero-T high projection, with its sole grade-ten center at 9. -/
private def soleTenNoTEdges : Finset (Fin 14 × Fin 14) :=
  {(0,13), (1,10), (2,10), (3,8), (4,6), (5,8), (6,9),
    (6,12), (7,11), (7,12), (8,9), (9,11), (9,13)}

/-- Undirected bare-high adjacency in the saved projection. -/
abbrev SoleTenNoTAdjacent (i j : Fin 14) : Prop :=
  (i,j) ∈ soleTenNoTEdges ∨ (j,i) ∈ soleTenNoTEdges

open Classical in
/-- The saved zero-T high projection cannot occur under the actual ambient
terminal assumptions. Ordinary growth starts at the bare ten of label 9;
the old high anchors are 6, 8, 11, 13 and only 1, 2, 10 remain available
outside that ten. The floor hypotheses apply to actual ordinary-local
terminals at ranks X, XI and XII; the ambient independence bound prevents
any later rank. -/
theorem sole_ten_saved_high_graph_contradiction {n : Nat} {G : SimpleGraph (Fin n)}
    (e : Fin 14 ↪ Fin n)
    (hEdges : ∀ i j, SoleTenNoTAdjacent i j ↔ Bare G (e i) (e j))
    (hSourceGrade : bareDegree G (e 9) = 10)
    (hOtherGrade : ∀ x ∈ univ.map e, x ≠ e 9 → bareDegree G x ≤ 9)
    (hLowGrade : ∀ x ∉ univ.map e, bareDegree G x ≤ 5)
    (hAlpha : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloor10 : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S → S.card = 10 →
      63 ≤ ∑ x ∈ univ \ S, min (bareContacts G S x) 2)
    (hFloor11 : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S → S.card = 11 →
      74 ≤ ∑ x ∈ univ \ S, min (bareContacts G S x) 2)
    (hFloor12 : ∀ S : Finset (Fin n), G.IsIndepSet S → OrdinaryLocal G S → S.card = 12 →
      84 ≤ ∑ x ∈ univ \ S, min (bareContacts G S x) 2) : False := by
  let H := univ.map e
  let I := univ.filter (Bare G (e 9))
  let oldLabels : Finset (Fin 14) := {6, 8, 11, 13}
  let availableLabels : Finset (Fin 14) := {1, 2, 10}
  let available := availableLabels.map e
  have hHigh (j : Fin 14) : e j ∈ H := mem_map.mpr ⟨j, mem_univ _, rfl⟩
  have hNeighborLabels : ∀ j : Fin 14, SoleTenNoTAdjacent 9 j ↔ j ∈ oldLabels := by
    decide
  have hBlockedLabels : ∀ j : Fin 14, j ∉ oldLabels → j ∉ availableLabels →
      ∃ i ∈ oldLabels, SoleTenNoTAdjacent j i := by
    decide
  have hOldBare : ∀ z ∈ I, Bare G (e 9) z := fun _ hz => (mem_filter.mp hz).2
  have hOldCard : I.card = 10 := hSourceGrade
  have hOldHighEq : I ∩ H = oldLabels.map e := by
    ext x
    simp only [mem_inter, I, H, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hxBare, j, _, rfl⟩
      exact ⟨j, (hNeighborLabels j).mp ((hEdges 9 j).mpr hxBare), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(hEdges 9 j).mp ((hNeighborLabels j).mpr hj), j, rfl⟩
  have hOldHigh : (I ∩ H).card = 4 := by
    rw [hOldHighEq, card_map]
    decide
  have hIIndependent : G.IsIndepSet I := by
    intro x hx y hy hne hxy
    have hxBare := hOldBare x hx
    have hyBare := hOldBare y hy
    exact hxBare.2 ⟨y, hyBare.1.symm, hxy.symm⟩
  obtain ⟨K, m, hKInd, hKLocal, hChain⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hIIndependent
  have hBounds := enlargement_chain_bounds hChain.toEnlargementChain
  have hm : m ≤ 2 := by
    have hh := hAlpha K hKInd
    omega
  have hRetain : (I ∩ K).Nonempty := by
    have hh := card_sdiff_add_card_inter I K
    apply card_pos.mp
    omega
  have hSourceOut : e 9 ∉ K := by
    intro hSourceIn
    obtain ⟨x, hx⟩ := hRetain
    obtain ⟨hxI, hxK⟩ := mem_inter.mp hx
    have hh := (hOldBare x hxI).1
    exact hKInd hSourceIn hxK hh.ne hh
  have hFloor : (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
      ∑ x ∈ univ \ K, min (bareContacts G K x) 2 := by
    by_cases h0 : m = 0
    · have hs : K.card = 10 := by omega
      simpa [h0] using hFloor10 K hKInd hKLocal hs
    · by_cases h1 : m = 1
      · have hs : K.card = 11 := by omega
        simpa [h0, h1] using hFloor11 K hKInd hKLocal hs
      · have h2 : m = 2 := by omega
        have hs : K.card = 12 := by omega
        simpa [h0, h1] using hFloor12 K hKInd hKLocal hs
  have hBlocked : ∀ x ∈ H \ I, x ∉ available → ∃ y ∈ I ∩ H, G.Adj x y := by
    intro x hx hxAvailable
    obtain ⟨hxH, hxI⟩ := mem_sdiff.mp hx
    obtain ⟨j, _, rfl⟩ := mem_map.mp hxH
    have hjOld : j ∉ oldLabels := by
      intro hj
      apply hxI
      exact mem_filter.mpr ⟨mem_univ _, (hEdges 9 j).mp ((hNeighborLabels j).mpr hj)⟩
    have hjAvailable : j ∉ availableLabels := by
      intro hj
      exact hxAvailable (mem_map.mpr ⟨j, hj, rfl⟩)
    obtain ⟨i, hi, hji⟩ := hBlockedLabels j hjOld hjAvailable
    refine ⟨e i, ?_, ((hEdges j i).mp hji).1⟩
    rw [hOldHighEq]
    exact mem_map.mpr ⟨i, hi, rfl⟩
  have hSmall : available.card ≤ 3 := by
    dsimp [available, availableLabels]
    simp
  exact sole_ten_bare_ten_blocked_terminal_contradiction
    (available := available) (exception := e 9) hChain hm hOldCard hOldHigh hOldBare
    (hHigh 9) hSourceOut hKInd hFloor
    (fun x hx hne => hOtherGrade x (mem_inter.mp hx).2 hne)
    (fun x _ hx => by simpa [hx] using le_of_eq hSourceGrade)
    (fun x hx => hLowGrade x (mem_sdiff.mp hx).2) hBlocked hSmall

end Erdos151.Order67
