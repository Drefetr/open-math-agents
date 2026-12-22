import Order67ThirteenHighNineGradeSevenSpokesOne
import Order67TenAnchorSizeTwoCost
import Order67TenAnchorCross

/-!
# The `t ≤ 2` grade-seven close at thirteen highs

Reference: `Erdos 151 Order 67 Proof.md`, line 3304.

Write `t = bareContacts G H u` for the number of high bare neighbours of a
grade-seven hub `u`.  The reference excludes `t ≤ 2` by showing that the bare
seven-set `A = N_b(u)` dominates `K = lows H ∪ (H.filter (Bare G u))` with
clique private fibres, then counting incidences to force many vertices of
`W = H \ insert u (H.filter (Bare G u))` to miss `A`, and finally extending a
non-adjacent missed pair to a forbidden independent nine-set.

This module formalizes the final contradiction conditional on the slot-counting
conclusion `¬ enlargesIn G A K`.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Removing a neighbour of `a` from the universe lowers its ordinary contact
count by one. -/
theorem ordinaryContacts_sdiff_singleton_adj {a u : Fin 67} (hau : G.Adj a u) :
    ordinaryContacts G (univ \ ({u} : Finset (Fin 67))) a + 1 = G.degree a := by
  classical
  have hN : G.neighborFinset a = univ.filter (G.Adj a) := by
    ext y
    simp [G.mem_neighborFinset]
  have hEq : (univ \ ({u} : Finset (Fin 67))).filter (G.Adj a) =
      (univ.filter (G.Adj a)) \ {u} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_singleton]
    tauto
  have hsub : ({u} : Finset (Fin 67)) ⊆ univ.filter (G.Adj a) := by
    intro y hy
    simp only [mem_singleton] at hy
    subst y
    simp [hau]
  have hinter : ({u} : Finset (Fin 67)) ∩ (univ.filter (G.Adj a)) = {u} :=
    inter_eq_left.mpr hsub
  have hcard : ordinaryContacts G (univ \ ({u} : Finset (Fin 67))) a =
      (G.neighborFinset a).card - 1 := by
    change ((univ \ ({u} : Finset (Fin 67))).filter (G.Adj a)).card = _
    rw [hEq, card_sdiff, hinter, card_singleton, ← hN]
  have hdeg : G.degree a = (G.neighborFinset a).card := by simp
  have hpos : 0 < (G.neighborFinset a).card := by
    rw [hN]
    exact card_pos.mpr ⟨u, by simp [hau]⟩
  rw [hcard, hdeg]
  omega

open Classical in
/-- A four-clique-free graph has a non-adjacent pair in any finset of size at
least four. -/
theorem exists_nonadjacent_pair_of_four_le_card {M : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hM : 4 ≤ M.card) :
    ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ¬ G.Adj x y := by
  classical
  by_contra hNo
  have hOne : ∀ S ⊆ M, G.IsIndepSet S → S.card ≤ 1 := by
    intro S hS hInd
    by_contra hBig
    obtain ⟨T, hTS, hT2⟩ := exists_subset_card_eq (show 2 ≤ S.card by omega)
    obtain ⟨x, y, hxy, hTeq⟩ := card_eq_two.mp hT2
    subst hTeq
    have hxT : x ∈ ({x, y} : Finset (Fin 67)) := by simp
    have hyT : y ∈ ({x, y} : Finset (Fin 67)) := by simp
    have hxA : ¬ G.Adj x y := hInd (hTS hxT) (hTS hyT) hxy
    exact hNo ⟨x, hS (hTS hxT), y, hS (hTS hyT), hxy, hxA⟩
  have h3 := card_le_three_of_independent_one hG hOne
  omega

open Classical in
/-- Ordinary contact counts can be summed from either side. -/
theorem sum_ordinaryContacts_comm (S T : Finset (Fin 67)) :
    (∑ x ∈ S, ordinaryContacts G T x) = ∑ y ∈ T, ordinaryContacts G S y := by
  classical
  calc
    _ = ∑ x ∈ S, (T.bipartiteAbove (G.Adj) x).card := by
      simp [ordinaryContacts, bipartiteAbove]
    _ = ∑ y ∈ T, (S.bipartiteBelow (G.Adj) y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (G.Adj)
    _ = _ := by
      apply sum_congr rfl
      intro y _
      change (S.bipartiteBelow (G.Adj) y).card = (S.filter (G.Adj y)).card
      congr 1
      ext x
      simp only [mem_bipartiteBelow, mem_filter]
      exact and_congr_right (fun _ => ⟨fun h => h.symm, fun h => h.symm⟩)

open Classical in
/-- Contacts to two disjoint parts avoiding `u`, plus the lost `u`-edge, cost at
most the degree budget. -/
theorem ordinaryContacts_union_add_degree_bound {a u : Fin 67} {K W : Finset (Fin 67)}
    (hK : K ⊆ univ \ ({u} : Finset (Fin 67)))
    (hW : W ⊆ univ \ ({u} : Finset (Fin 67)))
    (hKW : Disjoint K W)
    (hau : G.Adj a u) (hdeg : G.degree a ≤ 13) :
    ordinaryContacts G K a + ordinaryContacts G W a ≤ 12 := by
  classical
  have hU : ordinaryContacts G (univ \ ({u} : Finset (Fin 67))) a ≤ 12 := by
    have h := ordinaryContacts_sdiff_singleton_adj (G := G) hau
    omega
  have hdisj : Disjoint (K.filter (G.Adj a)) (W.filter (G.Adj a)) :=
    hKW.mono (filter_subset _ _) (filter_subset _ _)
  have hEq : ordinaryContacts G K a + ordinaryContacts G W a = ((K ∪ W).filter (G.Adj a)).card := by
    change (K.filter (G.Adj a)).card + (W.filter (G.Adj a)).card = ((K ∪ W).filter (G.Adj a)).card
    rw [filter_union, card_union_of_disjoint hdisj]
  have hsub : (K ∪ W).filter (G.Adj a) ⊆ (univ \ ({u} : Finset (Fin 67))).filter (G.Adj a) := by
    intro x hx
    obtain ⟨hxKW, hxadj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨union_subset hK hW hxKW, hxadj⟩
  have hle : ((K ∪ W).filter (G.Adj a)).card ≤
      ordinaryContacts G (univ \ ({u} : Finset (Fin 67))) a := card_le_card hsub
  omega

open Classical in
/-- At thirteen highs and ordinary independence nine, a grade-seven hub with at
most two high bare neighbours is impossible, provided its bare seven-set does
not enlarge inside `K = lows H ∪ (H.filter (Bare G u))`. -/
theorem thirteen_nine_grade_seven_t_le_two_close
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    {u : Fin 67} (hu : u ∈ H) (hu7 : bareDegree G u = 7)
    (ht : bareContacts G H u ≤ 2)
    (hNoJ : ¬ enlargesIn G ((univ : Finset (Fin 67)).filter (Bare G u))
       ((lows H) ∪ (H.filter (Bare G u)))) :
    False := by
  classical
  set A : Finset (Fin 67) := (univ : Finset (Fin 67)).filter (Bare G u) with hAdef
  set S : Finset (Fin 67) := H.filter (Bare G u) with hSdef
  set L : Finset (Fin 67) := univ \ H with hLdef
  set K : Finset (Fin 67) := L ∪ S with hKdef
  set W : Finset (Fin 67) := H \ insert u S with hWdef
  set t : ℕ := bareContacts G H u with htdef
  have hA7 : A.card = 7 := by
    simpa [hAdef, bareDegree] using hu7
  have hScard : S.card = t := by
    rw [hSdef, htdef]
    rfl
  have hLcard : L.card = 54 := by
    rw [hLdef, card_sdiff, inter_univ, hH]
    rfl
  have hdisjLS : Disjoint L S := by
    apply Finset.disjoint_left.mpr
    intro z hzL hzS
    rw [hLdef] at hzL
    rw [hSdef] at hzS
    exact (mem_sdiff.mp hzL).2 (mem_filter.mp hzS).1
  have hKcard : K.card = 54 + t := by
    rw [hKdef, card_union_of_disjoint hdisjLS, hLcard, hScard]
  have huS : u ∉ S := by
    rw [hSdef]
    intro h
    exact G.irrefl (mem_filter.mp h).2.1
  have hWsubH : W ⊆ H := by
    rw [hWdef]
    exact sdiff_subset
  have hWcard : W.card = 12 - t := by
    rw [hWdef, card_sdiff]
    have hsub : insert u S ⊆ H := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hzS
      · exact hu
      · rw [hSdef] at hzS
        exact (mem_filter.mp hzS).1
    rw [inter_eq_left.mpr hsub, hH, card_insert_of_notMem huS, hScard]
    omega
  have hAind : G.IsIndepSet A := by
    rw [hAdef]
    exact bareNeighbors_independent G univ u
  have hAK : A ⊆ K := by
    intro z hz
    have hzB : Bare G u z := by
      have hz' := hz
      rw [hAdef] at hz'
      exact (mem_filter.mp hz').2
    by_cases hzH : z ∈ H
    · rw [hKdef]
      exact mem_union_right L (by rw [hSdef]; exact mem_filter.mpr ⟨hzH, hzB⟩)
    · rw [hKdef]
      exact mem_union_left S (by rw [hLdef]; exact mem_sdiff.mpr ⟨mem_univ z, hzH⟩)
  have hKsub : K ⊆ univ \ ({u} : Finset (Fin 67)) := by
    intro z hz
    have hzu : z ≠ u := by
      intro h
      subst h
      rw [hKdef] at hz
      rcases mem_union.mp hz with hzL | hzS
      · rw [hLdef] at hzL
        exact (mem_sdiff.mp hzL).2 hu
      · rw [hSdef] at hzS
        exact huS hzS
    exact mem_sdiff.mpr ⟨mem_univ z, by simpa [mem_singleton] using hzu⟩
  have hWsub : W ⊆ univ \ ({u} : Finset (Fin 67)) := by
    intro z hz
    rw [hWdef] at hz
    have hzu : z ≠ u := by
      intro h
      exact (mem_sdiff.mp hz).2 (by simpa [h] using mem_insert_self u S)
    exact mem_sdiff.mpr ⟨mem_univ z, by simpa [mem_singleton] using hzu⟩
  have hKW : Disjoint K W := by
    apply Finset.disjoint_left.mpr
    intro z hzK hzW
    rw [hKdef] at hzK
    rw [hWdef] at hzW
    rcases mem_union.mp hzK with hzL | hzS
    · rw [hLdef] at hzL
      exact (mem_sdiff.mp hzL).2 (mem_sdiff.mp hzW).1
    · exact (mem_sdiff.mp hzW).2 (mem_insert_of_mem hzS)
  have hNoJK : ¬ enlargesIn G A K := by
    simpa [hAdef, hKdef, hLdef, hSdef, lows] using hNoJ
  obtain ⟨hDom, hClique⟩ := induced_local_of_no_enlargement hAind hAK hNoJK
  have hFiber : (oneContact G A (K \ A)).card ≤ 14 := by
    have hSum := sum_fiber_sizes G A (K \ A)
    rw [← hSum]
    have hEach : ∀ a ∈ A, (fiber G A (K \ A) a).card ≤ 2 :=
      fun a ha => fiber_card_le_two hG (hClique a ha)
    calc
      ∑ a ∈ A, (fiber G A (K \ A) a).card ≤ ∑ _a ∈ A, (2 : ℕ) := sum_le_sum hEach
      _ = 2 * A.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ = 14 := by rw [hA7]
  have hInc := induced_incidence_bound hAind hAK hDom
  have hKminA : K.card - A.card = 47 + t := by
    rw [hKcard, hA7]
    omega
  have hContact : 80 + 2 * t ≤ ∑ a ∈ A, ordinaryContacts G K a := by
    omega
  have hdegA (a : Fin 67) (ha : a ∈ A) : G.degree a ≤ 13 := by
    simpa using hNo14 (G.neighborFinset a) (Pack_Clique151Pivot_good_neighborhood G hG a)
  have hauA (a : Fin 67) (ha : a ∈ A) : G.Adj a u := by
    have hb : Bare G u a := by
      have h' := ha
      rw [hAdef] at h'
      exact (mem_filter.mp h').2
    exact hb.1.symm
  have hper (a : Fin 67) (ha : a ∈ A) :
      ordinaryContacts G K a + ordinaryContacts G W a ≤ 12 :=
    ordinaryContacts_union_add_degree_bound hKsub hWsub hKW (hauA a ha) (hdegA a ha)
  have hsumKW : (∑ a ∈ A, ordinaryContacts G K a) + (∑ a ∈ A, ordinaryContacts G W a) ≤ 84 := by
    have h := sum_le_sum (s := A) hper
    rw [sum_add_distrib] at h
    have hconst : (∑ _a ∈ A, (12 : ℕ)) = 84 := by
      rw [sum_const, smul_eq_mul, hA7]
    rw [hconst] at h
    exact h
  have hAWsum : (∑ a ∈ A, ordinaryContacts G W a) ≤ 4 - 2 * t := by
    omega
  have hsplit := card_filter_add_card_filter_not (s := W)
    (p := fun x => ordinaryContacts G A x = 0)
  have hsplitM : (W.filter (fun x => ordinaryContacts G A x = 0)).card +
      (W.filter (fun x => ¬ ordinaryContacts G A x = 0)).card = W.card := hsplit
  have hNonzero : (W.filter (fun x => ¬ ordinaryContacts G A x = 0)).card ≤
      ∑ x ∈ W, ordinaryContacts G A x := by
    have h1 : (W.filter (fun x => ¬ ordinaryContacts G A x = 0)).card =
        ∑ _x ∈ W.filter (fun x => ¬ ordinaryContacts G A x = 0), (1 : ℕ) := by simp
    rw [h1]
    calc
      ∑ _x ∈ W.filter (fun x => ¬ ordinaryContacts G A x = 0), (1 : ℕ)
          ≤ ∑ x ∈ W.filter (fun x => ¬ ordinaryContacts G A x = 0), ordinaryContacts G A x := by
            apply sum_le_sum
            intro x hx
            have hne : ordinaryContacts G A x ≠ 0 := (mem_filter.mp hx).2
            omega
      _ ≤ ∑ x ∈ W, ordinaryContacts G A x := by
            apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            intro x _ _
            exact Nat.zero_le _
  have hWA : (∑ x ∈ W, ordinaryContacts G A x) = ∑ a ∈ A, ordinaryContacts G W a :=
    sum_ordinaryContacts_comm W A
  have hsplitdeg := bare_grade_spoke_split (G := G) (H := H) u
  have ht1 : 1 ≤ t := by
    rw [htdef]
    have hsp := hSpokes u hu
    have := hu7
    rw [hsplitdeg] at this
    omega
  have ht2 : t ≤ 2 := by
    rw [htdef]
    exact ht
  have hMcard : 9 ≤ (W.filter (fun x => ordinaryContacts G A x = 0)).card := by
    rw [hWA] at hNonzero
    omega
  obtain ⟨x, hxM, y, hyM, hxy, hxynadj⟩ :=
    exists_nonadjacent_pair_of_four_le_card hG (by omega : 4 ≤
      (W.filter (fun x => ordinaryContacts G A x = 0)).card)
  have hxW : x ∈ W := (mem_filter.mp hxM).1
  have hx0 : ordinaryContacts G A x = 0 := (mem_filter.mp hxM).2
  have hyW : y ∈ W := (mem_filter.mp hyM).1
  have hy0 : ordinaryContacts G A y = 0 := (mem_filter.mp hyM).2
  have hxH : x ∈ H := hWsubH hxW
  have hyH : y ∈ H := hWsubH hyW
  have hxNotIns : x ∉ insert u S := (mem_sdiff.mp (by rwa [hWdef] at hxW)).2
  have hyNotIns : y ∉ insert u S := (mem_sdiff.mp (by rwa [hWdef] at hyW)).2
  have hxS : x ∉ S := fun h => hxNotIns (mem_insert_of_mem h)
  have hyS : y ∉ S := fun h => hyNotIns (mem_insert_of_mem h)
  have hxne : x ≠ u := by
    intro h
    exact hxNotIns (by rw [h]; exact mem_insert_self u S)
  have hyne : y ≠ u := by
    intro h
    exact hyNotIns (by rw [h]; exact mem_insert_self u S)
  have hxNotA : x ∉ A := fun h => (disjoint_left.mp hKW (hAK h)) hxW
  have hyNotA : y ∉ A := fun h => (disjoint_left.mp hKW (hAK h)) hyW
  have huA : u ∉ A := by
    rw [hAdef]
    intro h
    exact G.irrefl (mem_filter.mp h).2.1
  have huJaux : u ∉ insert x (insert y A) := by
    intro h
    rcases mem_insert.mp h with hux | h
    · exact hxne hux.symm
    rcases mem_insert.mp h with huy | h
    · exact hyne huy.symm
    · exact huA h
  have hxMissA : ∀ v ∈ A, ¬ G.Adj x v := by
    intro v hv hxv
    have hpos : 0 < ordinaryContacts G A x := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hxv⟩⟩
    omega
  have hyMissA : ∀ v ∈ A, ¬ G.Adj y v := by
    intro v hv hyv
    have hpos : 0 < ordinaryContacts G A y := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, hyv⟩⟩
    omega
  have hYind : G.IsIndepSet (insert y A : Finset (Fin 67)) :=
    indep_insert_of_misses (I := A) (x := y) hAind hyMissA
  have hJind : G.IsIndepSet (insert x (insert y A) : Finset (Fin 67)) := by
    apply indep_insert_of_misses (I := (insert y A : Finset (Fin 67))) (x := x) hYind
    intro v hv
    rcases mem_insert.mp hv with rfl | hvA
    · exact hxynadj
    · exact hxMissA v hvA
  have hxnotI : x ∉ insert y A := by simp [hxNotA, hxy]
  have hJcard : (insert x (insert y A)).card = 9 := by
    rw [card_insert_of_notMem hxnotI, card_insert_of_notMem hyNotA, hA7]
  have hJfilter : (insert x (insert y A)).filter (Bare G u) = A := by
    apply subset_antisymm
    · intro z hz
      rw [hAdef]
      exact mem_filter.mpr ⟨mem_univ z, (mem_filter.mp hz).2⟩
    · intro z hz
      have hAJ : A ⊆ insert x (insert y A) := by
        intro w hw
        exact mem_insert_of_mem (mem_insert_of_mem hw)
      refine mem_filter.mpr ⟨hAJ hz, ?_⟩
      have h' := hz
      rw [hAdef] at h'
      exact (mem_filter.mp h').2
  have hJbare : bareContacts G (insert x (insert y A)) u = 7 := by
    change ((insert x (insert y A)).filter (Bare G u)).card = 7
    rw [hJfilter, hA7]
  let J : Finset (Fin 67) := insert x (insert y A)
  have hJind' : G.IsIndepSet J := hJind
  have hJcard' : J.card = 9 := hJcard
  have huJ : u ∉ J := huJaux
  have hLocalJ := ordinary_local_of_maximum_independent hJind' (hJcard'.trans hAlpha.symm)
  have hFloorJ := effective_floor_at_local_nine hG hNo14 hJind' hLocalJ hJcard'
  change 52 ≤ effective G J at hFloorJ
  have hJLH : (J \ H).card = 7 - t := by
    have hEqJ : J \ H = A \ H := by
      change insert x (insert y A) \ H = A \ H
      ext z
      simp only [mem_sdiff, mem_insert]
      constructor
      · rintro ⟨hzJ, hzH⟩
        rcases hzJ with hzx | hzJ
        · rw [hzx] at hzH
          exact absurd hxH hzH
        rcases hzJ with hzy | hzA
        · rw [hzy] at hzH
          exact absurd hyH hzH
        · exact ⟨hzA, hzH⟩
      · rintro ⟨hzA, hzH⟩
        exact ⟨Or.inr (Or.inr hzA), hzH⟩
    rw [hEqJ]
    have hAH : A ∩ H = S := by
      ext z
      rw [hAdef, hSdef]
      simp [and_comm]
    have hcard := card_sdiff_add_card_inter A H
    rw [hAH, hScard, hA7] at hcard
    omega
  have hJIH : (J ∩ H).card ≤ t + 2 := by
    have hsub : J ∩ H ⊆ insert x (insert y S) := by
      intro z hz
      obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
      change z ∈ insert x (insert y A) at hzJ
      rcases mem_insert.mp hzJ with hzx | hzJ
      · rw [hzx]
        exact mem_insert_self x _
      rcases mem_insert.mp hzJ with hzy | hzA
      · rw [hzy]
        exact mem_insert_of_mem (mem_insert_self y S)
      · refine mem_insert_of_mem (mem_insert_of_mem ?_)
        rw [hSdef]
        refine mem_filter.mpr ⟨hzH, ?_⟩
        have h' := hzA
        rw [hAdef] at h'
        exact (mem_filter.mp h').2
    have hxnotS : x ∉ insert y S := by simp [hxS, hxy]
    have hinscard : (insert x (insert y S)).card = t + 2 := by
      rw [card_insert_of_notMem hxnotS, card_insert_of_notMem hyS, hScard]
    exact (card_le_card hsub).trans_eq hinscard
  have hB : (∑ v ∈ J, bareDegree G v) ≤ 49 + 2 * t := by
    have hLowSum : (∑ v ∈ J \ H, bareDegree G v) ≤ 5 * (J \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := J \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
    have hHighSum : (∑ v ∈ J ∩ H, bareDegree G v) ≤ 7 * (J ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := J ∩ H) (fun v hv => hGrade v (mem_inter.mp hv).2)
    have hsplitJ := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at hsplitJ
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJind'
  change (∑ v ∈ J, bareDegree G v) = effective G J +
    ∑ y ∈ univ \ J, (bareContacts G J y - 2) at hRaw
  have hexc : 5 ≤ ∑ y ∈ univ \ J, (bareContacts G J y - 2) := by
    have hmem : u ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ u, huJ⟩
    have hsingle := single_le_sum (s := univ \ J) (f := fun y => bareContacts G J y - 2)
      (fun _ _ => Nat.zero_le _) hmem
    have hJub : bareContacts G J u = 7 := hJbare
    omega
  omega

#print axioms thirteen_nine_grade_seven_t_le_two_close

end Erdos151.Order67.ElevenHighThirteen
