import Order67ThirteenHighNineGradeSevenSpokesThree
import Order67FourRegularMuTwo

/-!
# Closing the `t = 4` grade-seven case at thirteen highs

Reference: `Erdos 151 Order 67 Proof.md`, lines 3310-3318.

Let `u` be a grade-seven high with four high bare spokes and three low bare
spokes.  Its bare seven-set `A = N_b(u)` is maximal independent.  Since every
outside vertex meets `A`, the seven anchors have at most `7 * 12` contacts to the
59 ordinary outsiders other than `u`, so at least 34 of those outsiders are
private.  At most eight of the private outsiders are high, hence at least 26 are
low; some anchor therefore has four low private vertices, and a `K_4`-free
four-set contains a nonadjacent pair.

Replacing that anchor by the nonadjacent pair produces an independent eight-set
retaining six bare neighbours of `u`.  It is not ordinary local, because an
eight-set with six bare contacts would have private excess at least four, above
the local eight-set budget.  Any enlargement step yields an independent nine-set
retaining at least five bare neighbours and of width at most six.  Applying
`thirteen_nine_four_spoke_profile` gives the `(6,4)` configuration: the four
grade-seven anchors are exactly the bare high spokes, each sends exactly three
bare edges to the six other omitted highs, and each omitted high receives
exactly two of them.

The profile is uniform in the hub.  Applying it at each bare spoke shows that all
four bare high neighbours of a `b = 7, t = 4` high are again `b = 7, t = 4`;
therefore the eleven highs `{u} ∪ N_b(u) ∪ (H \ I \ {u})` are exactly the
`b = 7, t = 4` highs.  Their bare graph is four-regular, triangle-free, and every
nonadjacent pair has exactly two common bare neighbours, contradicting
`not_four_regular_mu_two_of_card_eleven`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem thirteen_bare_symm_close {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z, hzx, hzy⟩ => h.2 ⟨z, hzy, hzx⟩⟩

open Classical in
/-- At a grade-seven high with four high bare spokes and three low bare spokes,
some bare anchor carries a nonadjacent pair of low ordinary private vertices. -/
theorem thirteen_nine_low_private_pair_of_four_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) (hu4 : bareContacts G H u = 4) :
    ∃ a ∈ (univ.filter (Bare G u)), ∃ x y,
      x ≠ y ∧ x ∉ H ∧ y ∉ H ∧
      OrdinaryPrivateAt G (univ.filter (Bare G u)) a x ∧
      OrdinaryPrivateAt G (univ.filter (Bare G u)) a y ∧ ¬ G.Adj x y := by
  classical
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA7 : A.card = 7 := by simpa [A, bareDegree] using hu7
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hMax (T : Finset (Fin 67)) (hAT : A ⊆ T) (hT : G.IsIndepSet T) : T.card ≤ 7 :=
    thirteen_nine_no_eight_containing_bare_neighbors hG hNo14 hH hAlpha hLowGrade hSpokes
      hGrade hSeven hu hu7 hu4 T (by simpa [A] using hAT) hT
  have hDom (x : Fin 67) (hx : x ∉ A) : ∃ a ∈ A, G.Adj x a := by
    by_contra! hNo
    have hIns : G.IsIndepSet ((insert x A : Finset (Fin 67)) : Set (Fin 67)) :=
      indep_insert_of_misses hA hNo
    have hle := hMax (insert x A) (subset_insert x A) hIns
    rw [card_insert_of_notMem hx, hA7] at hle
    omega
  let O := ((univ : Finset (Fin 67)) \ A).erase u
  have huUniv : u ∈ (univ : Finset (Fin 67)) \ A := mem_sdiff.mpr ⟨mem_univ _, huA⟩
  have hOcard : O.card = 59 := by
    dsimp [O]
    rw [card_erase_of_mem huUniv, card_sdiff_of_subset (subset_univ A), hA7]
    norm_num
  have hDouble : (∑ x ∈ O, (A.filter (G.Adj x)).card) =
      ∑ a ∈ A, (O.filter (G.Adj a)).card := by
    calc
      (∑ x ∈ O, (A.filter (G.Adj x)).card)
          = ∑ x ∈ O, (A.bipartiteAbove G.Adj x).card := rfl
      _ = ∑ a ∈ A, (O.bipartiteBelow G.Adj a).card :=
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = ∑ a ∈ A, (O.filter (G.Adj a)).card := by
            apply sum_congr rfl
            intro a _
            congr 1
            ext x
            simp [G.adj_comm]
  have hUpper : (∑ a ∈ A, (O.filter (G.Adj a)).card) ≤ 84 := by
    have hEach (a : Fin 67) (ha : a ∈ A) : (O.filter (G.Adj a)).card ≤ 12 := by
      have hau : G.Adj a u := (mem_filter.mp ha).2.1.symm
      have hSub : O.filter (G.Adj a) ⊆
          (((univ : Finset (Fin 67)) \ ({u} : Finset (Fin 67))).filter (G.Adj a)) := by
        intro x hx
        obtain ⟨hxO, hxa⟩ := mem_filter.mp hx
        have hxu : x ≠ u := (mem_erase.mp hxO).1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simpa using hxu⟩, hxa⟩
      have hle := card_le_card hSub
      have hord := ordinaryContacts_sdiff_singleton_adj (G := G) hau
      change (((univ : Finset (Fin 67)) \ {u}).filter (G.Adj a)).card + 1 =
        G.degree a at hord
      have hdeg := hDegree a
      omega
    have hsum := sum_le_sum (s := A) hEach
    rw [sum_const, smul_eq_mul, hA7] at hsum
    omega
  let f : Fin 67 → ℕ := fun x => (A.filter (G.Adj x)).card
  let P := O.filter fun x => f x = 1
  have hP34 : 34 ≤ P.card := by
    have hPos (x : Fin 67) (hx : x ∈ O) : 1 ≤ f x := by
      obtain ⟨_, hxUA⟩ := mem_erase.mp hx
      obtain ⟨a, ha, hxa⟩ := hDom x (mem_sdiff.mp hxUA).2
      exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩⟩
    have hSplit : (∑ x ∈ O, f x) = (∑ x ∈ P, f x) + (∑ x ∈ O \ P, f x) := by
      have h := sum_sdiff (f := f) (show P ⊆ O from filter_subset _ _)
      omega
    have hPone : (∑ x ∈ P, f x) = P.card := by
      rw [show (∑ x ∈ P, f x) = ∑ _x ∈ P, (1 : ℕ) from
        sum_congr rfl fun x hx => (mem_filter.mp hx).2]
      simp
    have hPtwo : 2 * (O.card - P.card) ≤ ∑ x ∈ O \ P, f x := by
      have hEach (x : Fin 67) (hx : x ∈ O \ P) : 2 ≤ f x := by
        obtain ⟨hxO, hxNotP⟩ := mem_sdiff.mp hx
        have hpos := hPos x hxO
        by_contra! hlt
        have hone : f x = 1 := by omega
        exact hxNotP (mem_filter.mpr ⟨hxO, hone⟩)
      have hsum := sum_le_sum (s := O \ P) hEach
      rw [sum_const, smul_eq_mul] at hsum
      have hcard : (O \ P).card = O.card - P.card := card_sdiff_of_subset (filter_subset _ _)
      omega
    have hsplitA : (∑ a ∈ A, (O.filter (G.Adj a)).card) =
        (∑ x ∈ P, f x) + (∑ x ∈ O \ P, f x) := by
      rw [← hDouble]
      exact hSplit
    have hle : P.card + 2 * (O.card - P.card) ≤
        ∑ a ∈ A, (O.filter (G.Adj a)).card := by
      rw [hsplitA, hPone]
      omega
    have hfin : P.card + 2 * (O.card - P.card) ≤ 84 := hle.trans hUpper
    have hPle : P.card ≤ O.card := card_le_card (filter_subset _ _)
    omega
  have hHAin : (H ∩ A).card = 4 := by
    have hEq : (H ∩ A).card = (H.filter (Bare G u)).card := by
      congr 1
      ext z
      simp [A, and_comm]
    simpa [bareContacts] using hEq.trans hu4
  have hHHigh : (P.filter fun x => x ∈ H).card ≤ 8 := by
    have hsub : P.filter (fun x => x ∈ H) ⊆ (H \ A).erase u := by
      intro x hx
      obtain ⟨hxP, hxH⟩ := mem_filter.mp hx
      have hxO : x ∈ O := (mem_filter.mp hxP).1
      obtain ⟨hxu, hxUA⟩ := mem_erase.mp hxO
      exact mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, (mem_sdiff.mp hxUA).2⟩⟩
    have hHA : (H \ A).card + (H ∩ A).card = H.card := card_sdiff_add_card_inter H A
    have hH9 : (H \ A).card = 9 := by omega
    have huHA : u ∈ H \ A := mem_sdiff.mpr ⟨hu, huA⟩
    have hH8 : ((H \ A).erase u).card = 8 := by
      rw [card_erase_of_mem huHA, hH9]
    have := card_le_card hsub
    omega
  have hLow26 : 26 ≤ (P.filter fun x => x ∉ H).card := by
    have hpart := card_filter_add_card_filter_not (s := P) (p := fun x => x ∈ H)
    change (P.filter fun x => x ∈ H).card + (P.filter fun x => x ∉ H).card = P.card at hpart
    omega
  let L := P.filter fun x => x ∉ H
  have hLowL : 26 ≤ L.card := by
    change 26 ≤ (P.filter fun x => x ∉ H).card
    exact hLow26
  have hOneEq : oneContact G A L = L := by
    apply filter_eq_self.mpr
    intro x hx
    have hxP : x ∈ P := (mem_filter.mp hx).1
    change ordinaryContacts G A x = 1
    exact (mem_filter.mp hxP).2
  have hSome : ∃ a ∈ A, 4 ≤ (fiber G A L a).card := by
    by_contra! hAll
    have hsum : (∑ a ∈ A, (fiber G A L a).card) = L.card := by
      rw [sum_fiber_sizes, hOneEq]
    have hle : (∑ a ∈ A, (fiber G A L a).card) ≤ ∑ _a ∈ A, 3 :=
      sum_le_sum (fun a ha => by have := hAll a ha; omega)
    rw [sum_const, smul_eq_mul, hA7] at hle
    omega
  obtain ⟨a, ha, h4⟩ := hSome
  obtain ⟨x, hx, y, hy, hxy, hMiss⟩ :=
    exists_nonadjacent_pair_of_four_le_card (G := G) hG (M := fiber G A L a) h4
  have hxO : x ∈ O := (mem_filter.mp (mem_filter.mp (mem_filter.mp hx).1).1).1
  have hyO : y ∈ O := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).1).1).1
  have hxA : x ∉ A := (mem_sdiff.mp (mem_erase.mp hxO).2).2
  have hyA : y ∉ A := (mem_sdiff.mp (mem_erase.mp hyO).2).2
  have hxLow : x ∉ H := (mem_filter.mp (mem_filter.mp hx).1).2
  have hyLow : y ∉ H := (mem_filter.mp (mem_filter.mp hy).1).2
  refine ⟨a, by simpa [A] using ha, x, y, hxy, hxLow, hyLow, ?_, ?_, hMiss⟩
  · exact fiber_private (G := G) (J := A) (W := L) hx hxA
  · exact fiber_private (G := G) (J := A) (W := L) hy hyA

#print axioms thirteen_nine_low_private_pair_of_four_spokes

open Classical in
/-- At a grade-seven high with four high bare spokes and three low bare spokes,
there is an independent nine-set omitting the hub, retaining five of its bare
neighbours, and of high width at most six. -/
theorem thirteen_nine_exists_retained_five_of_four_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) (hu4 : bareContacts G H u = 4) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧
      5 ≤ bareContacts G I u ∧ (I ∩ H).card ≤ 6 := by
  classical
  let A := (univ : Finset (Fin 67)).filter (Bare G u)
  have hA7 : A.card = 7 := by simpa [A, bareDegree] using hu7
  have hA : G.IsIndepSet A := bareNeighbors_independent G univ u
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  obtain ⟨a, ha, x, y, hxy, hxLow, hyLow, hxpriv, hypriv, hMiss⟩ :=
    thirteen_nine_low_private_pair_of_four_spokes hG hNo14 hH hAlpha hLowGrade hSpokes
      hGrade hSeven hu hu7 hu4
  change a ∈ A at ha
  change OrdinaryPrivateAt G A a x at hxpriv
  change OrdinaryPrivateAt G A a y at hypriv
  let J := insert x (insert y (A.erase a))
  obtain ⟨hJ, hJcard⟩ := swap_two hA ha hxpriv hypriv hxy hMiss
  have hJ8 : J.card = 8 := by
    rw [hJcard, hA7]
  have huJ : u ∉ J := by
    intro h
    rcases mem_insert.mp h with hux | h
    · exact hxLow (hux ▸ hu)
    rcases mem_insert.mp h with huy | h
    · exact hyLow (huy ▸ hu)
    · exact huA (mem_of_mem_erase h)
  have hJretain : 6 ≤ bareContacts G J u := by
    have hsub : A.erase a ⊆ J.filter (Bare G u) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),
        (mem_filter.mp (mem_of_mem_erase hz)).2⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem ha, hA7] at hcard
    change 6 ≤ (J.filter (Bare G u)).card
    omega
  have hJretain' : 5 ≤ bareContacts G J u := le_trans (by norm_num) hJretain
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hNonlocal : ¬ OrdinaryLocal G J :=
    eight_not_ordinary_local_of_five_bare_contacts hG hDegree hJ hJ8 huJ hJretain'
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNonlocal
  have hI9 : I.card = 9 := by rw [hStep.size, hJ8]
  have hsubAJ : A.erase a ⊆ J := by
    intro z hz
    exact mem_insert_of_mem (mem_insert_of_mem hz)
  have hAI : 5 ≤ (A.erase a ∩ I).card := by
    have hsub : A.erase a \ I ⊆ J \ I := by
      intro z hz
      exact mem_sdiff.mpr ⟨hsubAJ (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩
    have hlost : (A.erase a \ I).card ≤ 1 := (card_le_card hsub).trans hStep.lost
    have hpart := card_sdiff_add_card_inter (A.erase a) I
    rw [card_erase_of_mem ha, hA7] at hpart
    omega
  have huI : u ∉ I := by
    intro huI
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (A.erase a ∩ I).card by omega)
    obtain ⟨hzA, hzI⟩ := mem_inter.mp hz
    have hzu : z ≠ u := fun h => huA (h ▸ mem_of_mem_erase hzA)
    exact hI huI hzI hzu.symm ((mem_filter.mp (mem_of_mem_erase hzA)).2.1)
  have hIretain : 5 ≤ bareContacts G I u := by
    have hsub : J.filter (Bare G u) \ I ⊆ J \ I := by
      intro z hz
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hz).1).1, (mem_sdiff.mp hz).2⟩
    have hlost : (J.filter (Bare G u) \ I).card ≤ 1 :=
      (card_le_card hsub).trans hStep.lost
    have hpart := card_sdiff_add_card_inter (J.filter (Bare G u)) I
    have hinter : (J.filter (Bare G u) ∩ I).card ≤ (I.filter (Bare G u)).card := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨(mem_inter.mp hz).2, (mem_filter.mp (mem_inter.mp hz).1).2⟩
    change 5 ≤ (I.filter (Bare G u)).card
    change 6 ≤ (J.filter (Bare G u)).card at hJretain
    omega
  have hJwidth : (J ∩ H).card ≤ 4 := by
    have hsub : J ∩ H ⊆ A ∩ H := by
      intro z hz
      obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzJ with rfl | hzJ
      · exact absurd hzH hxLow
      rcases mem_insert.mp hzJ with rfl | hzJ
      · exact absurd hzH hyLow
      · exact mem_inter.mpr ⟨mem_of_mem_erase hzJ, hzH⟩
    have hHAin : (A ∩ H).card = 4 := by
      have hEq : (A ∩ H).card = (H.filter (Bare G u)).card := by
        congr 1
        ext z
        simp [A, and_comm]
      simpa [bareContacts] using hEq.trans hu4
    exact (card_le_card hsub).trans_eq hHAin
  have hIwidth : (I ∩ H).card ≤ 6 := by
    have hsub : I ∩ H ⊆ (J ∩ H) ∪ (I \ J) := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      by_cases hzJ : z ∈ J
      · exact mem_union_left _ (mem_inter.mpr ⟨hzJ, hzH⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hzI, hzJ⟩)
    have hdiff : (I \ J).card ≤ 2 := by
      have hpart1 : (J \ I).card + (I ∩ J).card = J.card := by
        have h := card_sdiff_add_card_inter J I
        rwa [inter_comm J I] at h
      have hpart2 : (I \ J).card + (I ∩ J).card = I.card :=
        card_sdiff_add_card_inter I J
      have hsize : I.card = J.card + 1 := hStep.size
      have hlost : (J \ I).card ≤ 1 := hStep.lost
      omega
    calc
      (I ∩ H).card ≤ ((J ∩ H) ∪ (I \ J)).card := card_le_card hsub
      _ ≤ (J ∩ H).card + (I \ J).card := card_union_le _ _
      _ ≤ 4 + 2 := Nat.add_le_add hJwidth hdiff
      _ = 6 := by norm_num
  exact ⟨I, hI, hI9, huI, hIretain, hIwidth⟩

#print axioms thirteen_nine_exists_retained_five_of_four_spokes

open Classical in
/-- A high bare spoke of a grade-seven, four-spoke high is again a grade-seven
high with four high bare spokes. -/
theorem thirteen_nine_spoke_of_four_spokes
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {p : Fin 67} (hp : p ∈ H) (hp7 : bareDegree G p = 7) (hp4 : bareContacts G H p = 4) :
    ∀ q ∈ H.filter (Bare G p), bareDegree G q = 7 ∧ bareContacts G H q = 4 := by
  intro q hq
  obtain ⟨hqH, hpq⟩ := mem_filter.mp hq
  obtain ⟨I, hI, hI9, hpI, hKeep, hWidth⟩ :=
    thirteen_nine_exists_retained_five_of_four_spokes hG hNo14 hH hAlpha hLowGrade
      hSpokes hGrade hSeven hp hp7 hp4
  obtain ⟨hS6, hT4, hE3, hConc, hTeq, hW2, hWT, hTU⟩ :=
    thirteen_nine_four_spoke_profile hG hNo14 hH hAlpha hLowGrade hSpokes hGrade hSeven
      hp hp4 hI hI9 hpI hWidth hKeep
  have hqT : q ∈ (I ∩ H).filter (fun v => bareDegree G v = 7) := by
    rw [hTeq]
    exact hq
  have hq7 : bareDegree G q = 7 := (mem_filter.mp hqT).2
  have hqI : q ∈ I := (mem_inter.mp (mem_filter.mp hqT).1).1
  have hzero : bareContacts G (H ∩ I) q = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzHI, hqz⟩ := mem_filter.mp hz
    exact hI hqI (mem_inter.mp hzHI).2 hqz.1.ne hqz.1
  have hpart := bareContacts_partition (I := H) (H := I) (G := G) q
  have hpnotI : p ∉ I := hpI
  have hpHI : p ∈ H \ I := mem_sdiff.mpr ⟨hp, hpnotI⟩
  have hUp : H \ I = insert p ((H \ I).erase p) := by
    rw [insert_erase hpHI]
  have hHI : bareContacts G (H \ I) q = 1 + bareContacts G ((H \ I).erase p) q := by
    conv_lhs => rw [hUp]
    change (((insert p ((H \ I).erase p)).filter (Bare G q)).card) = _
    rw [filter_insert]
    have hqp : Bare G q p := thirteen_bare_symm_close hpq
    have hpNotU : p ∉ (H \ I).erase p := by simp
    rw [if_pos hqp, card_insert_of_notMem]
    · change (((H \ I).erase p).filter (Bare G q)).card + 1 =
        1 + (((H \ I).erase p).filter (Bare G q)).card
      omega
    · simp [hpNotU]
  have ht : bareContacts G H q = 4 := by
    rw [← hpart, hHI, hTU q hqT, hzero]
  exact ⟨hq7, ht⟩

#print axioms thirteen_nine_spoke_of_four_spokes

open Classical in
/-- A grade-seven hub with four high bare spokes is impossible at thirteen highs. -/
theorem thirteen_nine_four_spokes_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) (hu4 : bareContacts G H u = 4) :
    False := by
  classical
  obtain ⟨I, hI, hI9, huI, hKeep, hWidth⟩ :=
    thirteen_nine_exists_retained_five_of_four_spokes hG hNo14 hH hAlpha hLowGrade
      hSpokes hGrade hSeven hu hu7 hu4
  obtain ⟨hS6, hT4, hE3, hConc, hTeq, hW2, hWT, hTU⟩ :=
    thirteen_nine_four_spoke_profile hG hNo14 hH hAlpha hLowGrade hSpokes hGrade hSeven
      hu hu4 hI hI9 huI hWidth hKeep
  let U := (H \ I).erase u
  let T := H.filter (Bare G u)
  have hU6 : U.card = 6 := by
    have hpart : (H \ I).card + (H ∩ I).card = H.card := card_sdiff_add_card_inter H I
    have hHI6 : (H ∩ I).card = 6 := by
      rw [inter_comm]
      exact hS6
    have huHI : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
    dsimp [U]
    rw [card_erase_of_mem huHI]
    omega
  have hT4' : T.card = 4 := by
    dsimp [T]
    rw [← hTeq]
    exact hT4
  have huT : u ∉ T := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have huU : u ∉ U := by
    dsimp [U]
    simp
  have hTUdisj : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro z hzT hzU
    have hzT' : z ∈ (I ∩ H).filter (fun v => bareDegree G v = 7) := by
      rw [hTeq]
      exact hzT
    have hzI : z ∈ I := (mem_inter.mp (mem_filter.mp hzT').1).1
    have hzHI : z ∈ H \ I := (mem_erase.mp hzU).2
    exact (mem_sdiff.mp hzHI).2 hzI
  let V := insert u (T ∪ U)
  have hVcard : V.card = 11 := by
    have huNot : u ∉ T ∪ U := by
      intro h
      rcases mem_union.mp h with h | h
      · exact huT h
      · exact huU h
    dsimp [V]
    rw [card_insert_of_notMem huNot, card_union_of_disjoint hTUdisj, hT4', hU6]
  have hVH : V ⊆ H := by
    intro z hz
    dsimp [V] at hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hu
    rcases mem_union.mp hz with hzT | hzU
    · exact (mem_filter.mp hzT).1
    · exact (mem_sdiff.mp (mem_erase.mp hzU).2).1
  have hUH : U ⊆ H := by
    intro z hz
    exact (mem_sdiff.mp (mem_erase.mp hz).2).1
  have hVP : ∀ v ∈ V, bareDegree G v = 7 ∧ bareContacts G H v = 4 := by
    intro v hv
    dsimp [V] at hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨hu7, hu4⟩
    rcases mem_union.mp hv with hvT | hvU
    · exact thirteen_nine_spoke_of_four_spokes hG hNo14 hH hAlpha hLowGrade hSpokes
        hGrade hSeven hu hu7 hu4 v hvT
    · have hEqT : T = (I ∩ H).filter (fun v => bareDegree G v = 7) := by
        dsimp [T]
        exact hTeq.symm
      have h2 : (((I ∩ H).filter (fun v => bareDegree G v = 7)).filter (Bare G v)).card = 2 := by
        simpa [bareContacts] using hWT v hvU
      obtain ⟨t, ht⟩ := card_pos.mp (show 0 < (T.filter (Bare G v)).card by
        rw [hEqT]
        omega)
      obtain ⟨htT, htv⟩ := mem_filter.mp ht
      have htP := thirteen_nine_spoke_of_four_spokes hG hNo14 hH hAlpha hLowGrade
        hSpokes hGrade hSeven hu hu7 hu4 t htT
      exact thirteen_nine_spoke_of_four_spokes hG hNo14 hH hAlpha hLowGrade hSpokes
        hGrade hSeven (mem_filter.mp htT).1 htP.1 htP.2 v
        (mem_filter.mpr ⟨hUH hvU, thirteen_bare_symm_close htv⟩)
  have hGradeInV : ∀ z : Fin 67, z ∈ H → bareDegree G z = 7 → z ∈ V := by
    intro z hzH hz7
    by_contra hzV
    have hzNotHI : z ∉ H \ I := by
      intro h
      have hEqU : H \ I = insert u U := by
        dsimp [U]
        rw [insert_erase (mem_sdiff.mpr ⟨hu, huI⟩)]
      rw [hEqU] at h
      apply hzV
      dsimp [V]
      rcases mem_insert.mp h with rfl | hU
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_union_right T hU)
    have hzI : z ∈ I := by
      have hzU : z ∈ (H \ I) ∪ (H ∩ I) := by
        rw [sdiff_union_inter]
        exact hzH
      rcases mem_union.mp hzU with h | h
      · exact absurd h hzNotHI
      · exact (mem_inter.mp h).2
    have hzT : z ∈ (I ∩ H).filter (fun v => bareDegree G v = 7) :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨hzI, hzH⟩, hz7⟩
    apply hzV
    dsimp [V]
    have hzTlet : z ∈ T := by
      change z ∈ H.filter (Bare G u)
      rw [← hTeq]
      exact hzT
    exact mem_insert_of_mem (mem_union.mpr (Or.inl hzTlet))
  let W := {v : Fin 67 // v ∈ V}
  haveI : Fintype W := Fintype.ofFinite W
  let G' : SimpleGraph W :=
    { Adj := fun a b => Bare G a.1 b.1
      symm := ⟨fun a b h => thirteen_bare_symm_close h⟩
      loopless := ⟨fun a h => h.1.ne rfl⟩ }
  haveI : DecidableRel G'.Adj := fun a b => Classical.propDecidable _
  have hcard : Fintype.card W = 11 := by
    have := Fintype.card_coe V
    dsimp [W]
    omega
  have hdeg : ∀ v : W, G'.degree v = 4 := by
    intro v
    have hvV : v.1 ∈ V := v.2
    have hvt : bareContacts G H v.1 = 4 := (hVP v.1 hvV).2
    have hsub : H.filter (Bare G v.1) ⊆ V := by
      intro z hz
      obtain ⟨hzH, hvz⟩ := mem_filter.mp hz
      exact hGradeInV z hzH
        (thirteen_nine_spoke_of_four_spokes hG hNo14 hH hAlpha hLowGrade hSpokes
          hGrade hSeven (hVH hvV) (hVP v.1 hvV).1 (hVP v.1 hvV).2 z hz).1
    have hfilterEq : H.filter (Bare G v.1) = V.filter (Bare G v.1) := by
      apply Finset.Subset.antisymm
      · intro z hz
        exact mem_filter.mpr ⟨hsub hz, (mem_filter.mp hz).2⟩
      · intro z hz
        exact mem_filter.mpr ⟨hVH (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
    have hTcard : (H.filter (Bare G v.1)).card = 4 := by
      have := hvt
      simpa [bareContacts] using this
    have hneigh : (G'.neighborFinset v).card = (H.filter (Bare G v.1)).card := by
      apply Finset.card_bij (fun w _ => w.1)
      · intro w hw
        have hbadj : Bare G v.1 w.1 := (G'.mem_neighborFinset v w).mp hw
        exact hfilterEq ▸ mem_filter.mpr ⟨w.2, hbadj⟩
      · intro w1 _ w2 _ heq
        exact Subtype.ext heq
      · intro z hz
        have hzV : z ∈ V := hsub hz
        refine ⟨⟨z, hzV⟩, ?_, rfl⟩
        exact (G'.mem_neighborFinset v ⟨z, hzV⟩).mpr (mem_filter.mp hz).2
    change (G'.neighborFinset v).card = 4
    rw [hneigh, hTcard]
  have htri : ∀ a b c : W, G'.Adj a b → G'.Adj b c → G'.Adj c a → False := by
    intro a b c hab hbc hca
    exact hca.2 ⟨b.1, hbc.1, hab.1.symm⟩
  have hmu : ∀ a c : W, a ≠ c → ¬ G'.Adj a c →
      (Finset.univ.filter (fun x : W => G'.Adj a x ∧ G'.Adj c x)).card = 2 := by
    intro a c hac hnac
    have haV : a.1 ∈ V := a.2
    have hcV : c.1 ∈ V := c.2
    obtain ⟨ha7, ha4⟩ := hVP a.1 haV
    have haH : a.1 ∈ H := hVH haV
    obtain ⟨Ia, hIa, hIa9, haIa, haKeep, haWidth⟩ :=
      thirteen_nine_exists_retained_five_of_four_spokes hG hNo14 hH hAlpha hLowGrade
        hSpokes hGrade hSeven haH ha7 ha4
    obtain ⟨hSa6, hTa4, hEa3, hConca, hTeqa, hW2a, hWTa, hTUa⟩ :=
      thirteen_nine_four_spoke_profile hG hNo14 hH hAlpha hLowGrade hSpokes hGrade
        hSeven haH ha4 hIa hIa9 haIa haWidth haKeep
    have hcNotTa : c.1 ∉ H.filter (Bare G a.1) := fun h => hnac (mem_filter.mp h).2
    have hcNotIa : c.1 ∉ Ia := by
      intro hcIa
      have hcT : c.1 ∈ (Ia ∩ H).filter (fun v => bareDegree G v = 7) :=
        mem_filter.mpr ⟨mem_inter.mpr ⟨hcIa, hVH hcV⟩, (hVP c.1 hcV).1⟩
      rw [hTeqa] at hcT
      exact hcNotTa hcT
    have hcUa : c.1 ∈ (H \ Ia).erase a.1 :=
      mem_erase.mpr ⟨fun h => hac (Subtype.ext h.symm),
        mem_sdiff.mpr ⟨hVH hcV, hcNotIa⟩⟩
    have hcommon : (Finset.univ.filter (fun x : W => G'.Adj a x ∧ G'.Adj c x)).card =
        ((H.filter (Bare G a.1)).filter (Bare G c.1)).card := by
      apply Finset.card_bij (fun x _ => x.1)
      · intro x hx
        obtain ⟨_, hxa, hxc⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hVH x.2, hxa⟩, hxc⟩
      · intro x1 _ x2 _ heq
        exact Subtype.ext heq
      · intro z hz
        have hzTa : z ∈ H.filter (Bare G a.1) := (mem_filter.mp hz).1
        have hzGrade : bareDegree G z = 7 :=
          (thirteen_nine_spoke_of_four_spokes hG hNo14 hH hAlpha hLowGrade hSpokes
            hGrade hSeven haH ha7 ha4 z hzTa).1
        have hzV : z ∈ V := hGradeInV z (mem_filter.mp hzTa).1 hzGrade
        exact ⟨⟨z, hzV⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hzTa).2,
          (mem_filter.mp hz).2⟩, rfl⟩
    have hEqF : (H.filter (Bare G a.1)).filter (Bare G c.1) =
        ((Ia ∩ H).filter (fun v => bareDegree G v = 7)).filter (Bare G c.1) := by
      rw [hTeqa]
    have htwo : (((Ia ∩ H).filter (fun v => bareDegree G v = 7)).filter (Bare G c.1)).card = 2 := by
      simpa [bareContacts] using hWTa c.1 hcUa
    rw [hcommon, hEqF, htwo]
  exact not_four_regular_mu_two_of_card_eleven G' hcard hdeg htri hmu

#print axioms thirteen_nine_four_spokes_impossible

open Classical in
/-- At thirteen highs and ordinary independence nine, every grade-seven high has
at most two low bare spokes. -/
theorem thirteen_nine_grade_seven_spokes_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hH : H.card = 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → spokes G H v ≤ 3)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7) :
    spokes G H u ≤ 2 := by
  by_contra! hBig
  have hc3 : spokes G H u = 3 := by
    have := hSeven u hu hu7
    omega
  have hsplit := bare_grade_spoke_split (G := G) (H := H) u
  have ht4 : bareContacts G H u = 4 := by omega
  exact thirteen_nine_four_spokes_impossible hG hNo14 hH hAlpha hLowGrade hSpokes
    hGrade hSeven hu hu7 ht4

#print axioms thirteen_nine_grade_seven_spokes_le_two

end Erdos151.Order67.ElevenHighThirteen
