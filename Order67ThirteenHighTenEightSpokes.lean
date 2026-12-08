import Order67ThirteenHighTenInitial
import Order67ElevenHighThirteenAfterNine

/-!
# Thirteen highs at independence ten: the eight-spoke meeting lemma

Let `u` be a high and let `J` be a low independent eight-set retaining seven of
the eight low bare neighbours of `u`.  Every other high meets `J`.

If a high `x` misses `J`, then `insert x J` is an independent nine-set with one
high and bare degree sum at most `10 + 8*5 = 50`, so it is not ordinary local
(the local nine-floor is 52).  An enlargement step gives a maximum ten-set `K`
which loses at most one vertex, keeps at least six low bare neighbours of `u`,
and has at most three highs.  Hence `B(K) <= 65`.  Since `u` is a common bare
neighbour of at least six retained lows, `u` cannot belong to `K`, its excess is
at least four, and `effective(K) <= 61`, contradicting the local ten-floor 63.
-/

namespace Erdos151.Order67.ThirteenHighTen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)

variable {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}

open Classical in
/-- If a high misses a low independent eight-set retaining seven low bare
neighbours of another high, the local nine/ten floors give a contradiction. -/
theorem thirteen_ten_high_meets_low_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u x : Fin 67} (hu : u ∈ H) (hx : x ∈ H) (hxu : x ≠ u)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8)
    (hJLow : J ⊆ lows H)
    (hKeep : 7 ≤ (J.filter (Bare G u)).card) :
    ∃ j ∈ J, G.Adj x j := by
  classical
  by_contra! hmiss
  have hxJ : x ∉ J := fun h => (mem_sdiff.mp (hJLow h)).2 hx
  let J' := insert x J
  have hJ' : G.IsIndepSet J' := indep_insert_of_misses hJ hmiss
  have hJ'9 : J'.card = 9 := by
    dsimp [J']
    rw [card_insert_of_notMem hxJ, hJ8]
  have hB : (∑ v ∈ J', bareDegree G v) ≤ 50 := by
    have hsum : (∑ v ∈ J', bareDegree G v) =
        bareDegree G x + ∑ v ∈ J, bareDegree G v := by
      dsimp [J']
      rw [sum_insert hxJ]
    have hxle : bareDegree G x ≤ 10 := thirteen_ten_bare_degree_le_ten hAlpha x
    have hJle : (∑ v ∈ J, bareDegree G v) ≤ 5 * J.card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := J) (fun v hv =>
        hLow v (mem_sdiff.mp (hJLow hv)).2)
    omega
  have hNonlocal : ¬ OrdinaryLocal G J' := by
    intro hLocal
    have hFloor : 52 ≤ effective G J' :=
      effective_floor_at_local_nine hG hNo14 hJ' hLocal hJ'9
    have hEff := bareDegree_sum_eq_effective_add_excess hJ'
    change (∑ v ∈ J', bareDegree G v) = effective G J' +
      ∑ z ∈ univ \ J', (bareContacts G J' z - 2) at hEff
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ' hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hJ'9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK : 63 ≤ effective G K :=
    effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hCKeep : 6 ≤ (K.filter (Bare G u)).card := by
    have hsub : J.filter (Bare G u) ⊆ J' := fun v hv => mem_insert_of_mem (mem_filter.mp hv).1
    have hloss : (J.filter (Bare G u) \ K).card ≤ 1 := by
      apply (card_le_card ?_).trans hStep.lost
      intro v hv
      exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
    have hpart := card_sdiff_add_card_inter (J.filter (Bare G u)) K
    have hinter : (J.filter (Bare G u) ∩ K).card ≤ (K.filter (Bare G u)).card := by
      apply card_le_card
      intro v hv
      exact mem_filter.mpr ⟨(mem_inter.mp hv).2, (mem_filter.mp (mem_inter.mp hv).1).2⟩
    change 6 ≤ (K.filter (Bare G u)).card
    omega
  have huK : u ∉ K := by
    intro huK
    obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (K.filter (Bare G u)).card by omega)
    have hcK : c ∈ K := (mem_filter.mp hc).1
    have hbare : Bare G u c := (mem_filter.mp hc).2
    exact hK huK hcK hbare.1.ne hbare.1
  have hExcess : 4 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
    have hmem : u ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, huK⟩
    have hsingle := single_le_sum (s := univ \ K)
      (f := fun z => bareContacts G K z - 2) (fun _ _ => Nat.zero_le _) hmem
    have hcontacts : 6 ≤ bareContacts G K u := by
      change 6 ≤ (K.filter (Bare G u)).card
      exact hCKeep
    omega
  have hHighCard : (K ∩ H).card ≤ 3 := by
    have hsub : K ∩ H ⊆ insert x (K \ J') := by
      intro v hv
      obtain ⟨hvK, hvH⟩ := mem_inter.mp hv
      by_cases hvJ' : v ∈ J'
      · have hvx : v = x := by
          rcases mem_insert.mp hvJ' with rfl | hvJ
          · rfl
          · exact absurd hvH (mem_sdiff.mp (hJLow hvJ)).2
        exact hvx ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hvK, hvJ'⟩)
    have hxNot : x ∉ K \ J' := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem hxNot] at hcard
    have hdiff : (K \ J').card ≤ 2 := by
      have hpart1 : (K \ J').card + (K ∩ J').card = K.card :=
        card_sdiff_add_card_inter K J'
      have hpart2 : (J' \ K).card + (J' ∩ K).card = J'.card :=
        card_sdiff_add_card_inter J' K
      rw [inter_comm J' K] at hpart2
      have hsize : K.card = J'.card + 1 := hStep.size
      have hlost : (J' \ K).card ≤ 1 := hStep.lost
      omega
    omega
  have hBK : (∑ v ∈ K, bareDegree G v) ≤ 65 := by
    have hHighSum : (∑ v ∈ K ∩ H, bareDegree G v) ≤ 10 * (K ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K ∩ H) (fun v _ => thirteen_ten_bare_degree_le_ten hAlpha v)
    have hLowSum : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
    have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    have hcard : (K \ H).card + (K ∩ H).card = 10 := by
      rw [card_sdiff_add_card_inter]
      exact hK10
    omega
  have hEff := bareDegree_sum_eq_effective_add_excess hK
  change (∑ v ∈ K, bareDegree G v) = effective G K +
    ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hEff
  omega

#print axioms thirteen_ten_high_meets_low_eight

open Classical in
/-- A high with eight low bare neighbours has no high neighbours at all: its bare
degree is exactly eight and it is isolated from the other highs. -/
theorem thirteen_ten_eight_spoke_isolated
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hc : spokes G H u = 8) :
    bareContacts G H u = 0 ∧ bareDegree G u = 8 ∧
      (∀ x ∈ H, x ≠ u → ¬ G.Adj x u) := by
  classical
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by simpa [C, spokes, bareContacts] using hc
  have hCind : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hClow : C ⊆ lows H := filter_subset _ _
  have hCkeep : 7 ≤ (C.filter (Bare G u)).card := by
    have hself : C.filter (Bare G u) = C := by
      apply filter_eq_self.mpr
      intro v hv
      exact (mem_filter.mp hv).2
    rw [hself, hC8]
    norm_num
  have hNoHigh (x : Fin 67) (hx : x ∈ H) (hxu : x ≠ u) : ¬ G.Adj x u := by
    obtain ⟨c, hcC, hxc⟩ := thirteen_ten_high_meets_low_eight hG hNo14 hH hAlpha
      hLow hu hx hxu hCind hC8 hClow hCkeep
    have hbare : Bare G u c := (mem_filter.mp hcC).2
    intro hxuAdj
    exact hbare.2 ⟨x, hxuAdj, hxc⟩
  have hzero : bareContacts G H u = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxH : x ∈ H := (mem_filter.mp hx).1
    have hbare : Bare G u x := (mem_filter.mp hx).2
    have hxu : x ≠ u := hbare.1.ne.symm
    exact hNoHigh x hxH hxu hbare.1.symm
  refine ⟨hzero, ?_, hNoHigh⟩
  have hsplit := Erdos151.Order67.ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) u
  omega

#print axioms thirteen_ten_eight_spoke_isolated

open Classical in
/-- There is no independent nine-set consisting only of lows at independence
ten and thirteen highs. -/
theorem thirteen_ten_no_low_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJlow : J ⊆ lows H) (hJ9 : J.card = 9) :
    False := by
  classical
  by_cases hLocal : OrdinaryLocal G J
  · have hFloor : 52 ≤ effective G J :=
      effective_floor_at_local_nine hG hNo14 hJ hLocal hJ9
    have hB : (∑ v ∈ J, bareDegree G v) ≤ 45 := by
      have h := sum_le_sum (s := J) (fun v hv =>
        hLow v (mem_sdiff.mp (hJlow hv)).2)
      rw [sum_const, smul_eq_mul, hJ9] at h
      omega
    have hEff := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J +
      ∑ z ∈ univ \ J, (bareContacts G J z - 2) at hEff
    omega
  · obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ hLocal
    have hK10 : K.card = 10 := by rw [hStep.size, hJ9]
    have hKlocal : OrdinaryLocal G K :=
      ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
    have hFloor : 63 ≤ effective G K :=
      effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
    have hHighCard : (K ∩ H).card ≤ 2 := by
      have hsub : K ∩ H ⊆ K \ J := by
        intro v hv
        obtain ⟨hvK, hvH⟩ := mem_inter.mp hv
        exact mem_sdiff.mpr ⟨hvK, fun hvJ => (mem_sdiff.mp (hJlow hvJ)).2 hvH⟩
      have hdiff : (K \ J).card ≤ 2 := by
        have hpart1 : (K \ J).card + (K ∩ J).card = K.card :=
          card_sdiff_add_card_inter K J
        have hpart2 : (J \ K).card + (J ∩ K).card = J.card :=
          card_sdiff_add_card_inter J K
        rw [inter_comm J K] at hpart2
        have hsize : K.card = J.card + 1 := hStep.size
        have hlost : (J \ K).card ≤ 1 := hStep.lost
        omega
      exact (card_le_card hsub).trans hdiff
    have hB : (∑ v ∈ K, bareDegree G v) ≤ 60 := by
      have hHighSum : (∑ v ∈ K ∩ H, bareDegree G v) ≤ 10 * (K ∩ H).card := by
        simpa [Nat.mul_comm] using
          sum_le_sum (s := K ∩ H) (fun v _ => thirteen_ten_bare_degree_le_ten hAlpha v)
      have hLowSum : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
        simpa [Nat.mul_comm] using
          sum_le_sum (s := K \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
      have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
      rw [sdiff_inter_self_left] at hCut
      have hcard : (K \ H).card + (K ∩ H).card = 10 := by
        rw [card_sdiff_add_card_inter]
        exact hK10
      omega
    have hEff := bareDegree_sum_eq_effective_add_excess hK
    change (∑ v ∈ K, bareDegree G v) = effective G K +
      ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hEff
    omega

#print axioms thirteen_ten_no_low_nine

open Classical in
/-- A high with eight low bare neighbours is pure of ordinary degree eight. -/
theorem thirteen_ten_eight_spoke_pure
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hc : spokes G H u = 8) :
    G.degree u = 8 ∧ ∀ x, G.Adj u x → Bare G u x := by
  classical
  obtain ⟨hzero, hbare8, hNoHigh⟩ :=
    thirteen_ten_eight_spoke_isolated hG hNo14 hH hAlpha hLow hu hc
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := by simpa [C, spokes, bareContacts] using hc
  have hCind : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hNoExtra (x : Fin 67) (hxLow : x ∉ H) (hux : G.Adj u x) : Bare G u x := by
    by_contra hnb
    have hxNotC : x ∉ C := fun hx => hnb (mem_filter.mp hx).2
    have hdisj : ∀ c ∈ C, ¬ G.Adj x c := by
      intro c hcC hxc
      exact (mem_filter.mp hcC).2.2 ⟨x, hux.symm, hxc⟩
    have hind : G.IsIndepSet ((insert x C : Finset (Fin 67)) : Set (Fin 67)) :=
      indep_insert_of_misses (I := C) (x := x) hCind (fun c hcC => hdisj c hcC)
    have hcard : (insert x C).card = 9 := by
      rw [card_insert_of_notMem hxNotC, hC8]
    have hlow : insert x C ⊆ lows H := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hvC
      · exact mem_sdiff.mpr ⟨mem_univ _, hxLow⟩
      · exact filter_subset _ _ hvC
    exact thirteen_ten_no_low_nine hG hNo14 hAlpha hLow hind hlow hcard
  have hAdjBare (x : Fin 67) (hx : G.Adj u x) : Bare G u x := by
    by_cases hxH : x ∈ H
    · have hxu : x ≠ u := hx.ne.symm
      exact absurd hx.symm (hNoHigh x hxH hxu)
    · exact hNoExtra x hxH hx
  constructor
  · have hfilter : (univ.filter (G.Adj u)) = univ.filter (Bare G u) := by
      ext x
      constructor
      · intro hx
        exact mem_filter.mpr ⟨mem_univ _, hAdjBare x (mem_filter.mp hx).2⟩
      · intro hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩
    have hdeg : G.degree u = (univ.filter (G.Adj u)).card := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext x
      simp [G.mem_neighborFinset]
    rw [hdeg, hfilter]
    simpa [bareDegree] using hbare8
  · exact hAdjBare

#print axioms thirteen_ten_eight_spoke_pure

open Classical in
/-- No maximum ten-set with at most three highs can retain six bare neighbours of
an omitted vertex: it would have bare sum at most `65` and excess at least `4`,
below the local floor `63`. -/
theorem thirteen_ten_no_three_high_ten_set
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {v : Fin 67} {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hvK : v ∉ K) (hhigh : (K ∩ H).card ≤ 3)
    (hretain : 6 ≤ bareContacts G K v) : False := by
  classical
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloor : 63 ≤ effective G K :=
    effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hB : (∑ x ∈ K, bareDegree G x) ≤ 65 := by
    have hHighSum : (∑ x ∈ K ∩ H, bareDegree G x) ≤ 10 * (K ∩ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K ∩ H) (fun x _ => thirteen_ten_bare_degree_le_ten hAlpha x)
    have hLowSum : (∑ x ∈ K \ H, bareDegree G x) ≤ 5 * (K \ H).card := by
      simpa [Nat.mul_comm] using
        sum_le_sum (s := K \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    have hcard : (K \ H).card + (K ∩ H).card = 10 := by
      rw [card_sdiff_add_card_inter]
      exact hK10
    omega
  have hExcess : 4 ≤ ∑ z ∈ univ \ K, (bareContacts G K z - 2) := by
    have hmem : v ∈ univ \ K := mem_sdiff.mpr ⟨mem_univ _, hvK⟩
    have hsingle := single_le_sum (s := univ \ K)
      (f := fun z => bareContacts G K z - 2) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hEff := bareDegree_sum_eq_effective_add_excess hK
  change (∑ x ∈ K, bareDegree G x) = effective G K +
    ∑ z ∈ univ \ K, (bareContacts G K z - 2) at hEff
  omega

#print axioms thirteen_ten_no_three_high_ten_set

end Erdos151.Order67.ThirteenHighTen
