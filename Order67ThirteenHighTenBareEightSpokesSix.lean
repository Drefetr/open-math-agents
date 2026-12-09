import Order67ThirteenHighTenSpokesSevenClose
import Order67PrivateGroups

/-!
# Thirteen highs at independence ten: no seven-spoke high when bare degree is at most eight

If every high has bare degree at most eight, then every high has at most six low
bare spokes.  The proof follows the reference's `b <= 8` branch:

* every low independent eight-set dominates `G` and has clique ordinary private
  fibers, hence at most sixteen private vertices;
* therefore no low independent eight-set retains five low bare neighbours of a
  fixed high `u` (the ordinary private count would exceed sixteen);
* the seven low bare neighbours of a seven-spoke high `u` then dominate the low
  graph and have at most fourteen private lows, forcing at least eight highs to
  miss them; a nonadjacent missed pair produces a forbidden width-two ten-set.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two
  ordinaryContacts fiber_card_le_two)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- The bare-degree sum over any set is at most eight per high and five per low. -/
private theorem thirteen_ten_bare_sum_le_width
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 8) (K : Finset (Fin 67)) :
    (∑ v ∈ K, bareDegree G v) ≤ 8 * (K ∩ H).card + 5 * (K \ H).card := by
  have hHighSum : (∑ v ∈ K ∩ H, bareDegree G v) ≤ 8 * (K ∩ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := K ∩ H) (fun v hv => hB v (mem_inter.mp hv).2)
  have hLowSum : (∑ v ∈ K \ H, bareDegree G v) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := K \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
  have hCut := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  omega

open Classical in
/-- The effective count never exceeds the bare-degree sum. -/
private theorem thirteen_ten_effective_le_bare_sum {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) :
    effective G I ≤ ∑ v ∈ I, bareDegree G v := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) =
    effective G I + ∑ z ∈ univ \ I, (bareContacts G I z - 2) at hRaw
  calc effective G I ≤ effective G I +
        ∑ z ∈ univ \ I, (bareContacts G I z - 2) := by omega
    _ = ∑ v ∈ I, bareDegree G v := hRaw.symm

open Classical in
/-- Every low independent eight-set dominates `G` when all highs have bare degree
at most eight. -/
private theorem thirteen_ten_low_eight_dominates
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H) :
    ∀ x ∉ J, ∃ a ∈ J, G.Adj x a := by
  intro x hxJ
  by_contra hmiss
  push Not at hmiss
  have hJ' : G.IsIndepSet (insert x J : Finset (Fin 67)) := indep_insert_of_misses hJ hmiss
  have hJ'9 : (insert x J).card = 9 := by rw [card_insert_of_notMem hxJ, hJ8]
  have hJ'width : ((insert x J) ∩ H).card ≤ 1 := by
    have hsub : (insert x J) ∩ H ⊆ {x} := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzI with rfl | hzJ
      · exact mem_singleton_self _
      · exact absurd hzH ((mem_sdiff.mp (hJL hzJ)).2)
    simpa using card_le_card hsub
  have hcard9 : ((insert x J) \ H).card + ((insert x J) ∩ H).card = 9 := by
    rw [card_sdiff_add_card_inter]; exact hJ'9
  have hB9 : (∑ v ∈ insert x J, bareDegree G v) ≤ 48 := by
    have hSum := thirteen_ten_bare_sum_le_width hLow hB (insert x J)
    omega
  have hNonlocal : ¬ OrdinaryLocal G (insert x J) := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine hG hNo14 hJ' hLoc hJ'9
    have hEffLe := thirteen_ten_effective_le_bare_sum hJ'
    have h52 : 52 ≤ ∑ v ∈ insert x J, bareDegree G v := le_trans hFloor hEffLe
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hJ' hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hJ'9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK := effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hWidthK : (K ∩ H).card ≤ 4 := by
    have := AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  have hcardK : (K \ H).card + (K ∩ H).card = 10 := by
    rw [card_sdiff_add_card_inter]; exact hK10
  have hBK : (∑ v ∈ K, bareDegree G v) ≤ 62 := by
    have hSum := thirteen_ten_bare_sum_le_width hLow hB K
    omega
  have hEffLeK := thirteen_ten_effective_le_bare_sum hK
  have h63 : 63 ≤ ∑ v ∈ K, bareDegree G v := le_trans hFloorK hEffLeK
  omega

open Classical in
/-- Two ordinary private vertices of a low independent eight-set are adjacent when
all highs have bare degree at most eight. -/
private theorem thirteen_ten_low_eight_private_adjacent
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H)
    {a x y : Fin 67} (ha : a ∈ J)
    (hx : OrdinaryPrivateAt G J a x) (hy : OrdinaryPrivateAt G J a y)
    (hxy : x ≠ y) : G.Adj x y := by
  by_contra hMiss
  let I := insert x (insert y (J.erase a))
  obtain ⟨hI, hSize⟩ := swap_two hJ ha hx hy hxy hMiss
  change G.IsIndepSet I at hI
  change I.card = J.card + 1 at hSize
  have hI9 : I.card = 9 := by omega
  have hISub : I ∩ H ⊆ {x, y} := by
    intro z hz
    obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzI with rfl | hzI
    · exact mem_insert_self _ _
    rcases mem_insert.mp hzI with rfl | hzI
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact absurd hzH ((mem_sdiff.mp (hJL (mem_of_mem_erase hzI))).2)
  have hIwidth : (I ∩ H).card ≤ 2 := by
    have h2 : ({x, y} : Finset (Fin 67)).card = 2 := by
      rw [card_insert_of_notMem (by simpa using hxy), card_singleton]
    have := card_le_card hISub
    omega
  have hcard9 : (I \ H).card + (I ∩ H).card = 9 := by
    rw [card_sdiff_add_card_inter]; exact hI9
  have hB9 : (∑ v ∈ I, bareDegree G v) ≤ 51 := by
    have hSum := thirteen_ten_bare_sum_le_width hLow hB I
    omega
  have hNonlocal : ¬ OrdinaryLocal G I := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine hG hNo14 hI hLoc hI9
    have hEffLe := thirteen_ten_effective_le_bare_sum hI
    have h52 : 52 ≤ ∑ v ∈ I, bareDegree G v := le_trans hFloor hEffLe
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hI9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK := effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hWidthK : (K ∩ H).card ≤ 4 := by
    have := AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  have hcardK : (K \ H).card + (K ∩ H).card = 10 := by
    rw [card_sdiff_add_card_inter]; exact hK10
  have hBK : (∑ v ∈ K, bareDegree G v) ≤ 62 := by
    have hSum := thirteen_ten_bare_sum_le_width hLow hB K
    omega
  have hEffLeK := thirteen_ten_effective_le_bare_sum hK
  have h63 : 63 ≤ ∑ v ∈ K, bareDegree G v := le_trans hFloorK hEffLeK
  omega

open Classical in
/-- A low independent eight-set has at most sixteen ordinary private vertices when
all highs have bare degree at most eight. -/
private theorem thirteen_ten_low_eight_private_le_sixteen
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H) :
    (oneContact G J (univ \ J)).card ≤ 16 := by
  rw [← sum_fiber_sizes G J (univ \ J)]
  have hClique (a : Fin 67) (ha : a ∈ J) :
      G.IsClique (fiber G J (univ \ J) a : Set (Fin 67)) := by
    intro x hx y hy hxy
    exact thirteen_ten_low_eight_private_adjacent hG hNo14 hAlpha hLow hB hJ hJ8 hJL ha
      (fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2)
      (fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2) hxy
  have h := sum_le_sum (s := J) (fun a ha => fiber_card_le_two hG (hClique a ha))
  simpa [hJ8] using h

open Classical in
/-- No low independent eight-set retains five low bare neighbours of a high when
all highs have bare degree at most eight. -/
private theorem thirteen_ten_low_eight_not_retain_five
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ8 : J.card = 8) (hJL : J ⊆ lows H)
    {u : Fin 67} (huH : u ∈ H) (hRetain : 5 ≤ bareContacts G J u) : False := by
  have hDom := thirteen_ten_low_eight_dominates hG hNo14 hAlpha hLow hB hJ hJ8 hJL
  have hPriv := thirteen_ten_low_eight_private_le_sixteen hG hNo14 hAlpha hLow hB hJ hJ8 hJL
  have huJ : u ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 huH
  have hDegreeCap (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hOrd := ordinary_private_card_add_degree_sum hJ hDom
  change (∑ v ∈ J, G.degree v) + (oneContact G J (univ \ J)).card =
    2 * (67 - J.card) + ∑ v ∈ univ \ J, ((J.filter (G.Adj v)).card - 2) at hOrd
  have hCharge := single_le_sum (s := univ \ J) (f := fun v => (J.filter (G.Adj v)).card - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
  have hContacts : 5 ≤ (J.filter (G.Adj u)).card := by
    have hsub : J.filter (Bare G u) ⊆ J.filter (G.Adj u) := fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.1⟩
    exact hRetain.trans (card_le_card hsub)
  have hDeg := sum_le_sum (s := J) (fun v _ => hDegreeCap v)
  simp only [sum_const, smul_eq_mul, hJ8] at hDeg
  omega

open Classical in
/-- If every high has bare degree at most eight, then every high has at most six
low bare spokes. -/
theorem ten_spokes_le_six_of_thirteen_highs_of_bare_le_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hH : H.card = 13) (hB : ∀ v ∈ H, bareDegree G v ≤ 8)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 6 := by
  by_contra! hLarge
  have hSpokes7 : spokes G H u ≤ 7 :=
    ten_spokes_le_seven_of_thirteen_highs hG hNo14 hAlpha hLow hH hu
  have hu7 : spokes G H u = 7 := by omega
  let C := (lows H).filter (Bare G u)
  have hC7 : C.card = 7 := by simpa [C, spokes, bareContacts] using hu7
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have huC : u ∉ C := fun hv => (mem_sdiff.mp (hCL hv)).2 hu
  have hLowsCard : (lows H).card = 54 := by simp [lows, card_sdiff, hH]
  -- `C` dominates the low graph.
  have hDomLows : ∀ w ∈ lows H, w ∉ C → ∃ c ∈ C, G.Adj w c := by
    intro w hwL hwC
    by_contra! hmiss
    have hJ : G.IsIndepSet (insert w C : Finset (Fin 67)) := indep_insert_of_misses hC hmiss
    have hJ8 : (insert w C).card = 8 := by rw [card_insert_of_notMem hwC, hC7]
    have hJL : insert w C ⊆ lows H := insert_subset hwL hCL
    have hRetain : 5 ≤ bareContacts G (insert w C) u := by
      have hsub : C ⊆ (insert w C).filter (Bare G u) := fun c hc =>
        mem_filter.mpr ⟨mem_insert_of_mem hc, hOld c hc⟩
      have := card_le_card hsub
      change 5 ≤ ((insert w C).filter (Bare G u)).card
      omega
    exact thirteen_ten_low_eight_not_retain_five hG hNo14 hAlpha hLow hB hJ hJ8 hJL hu hRetain
  -- private lows of `C` form cliques, hence are at most fourteen.
  have hFiberLe (a : Fin 67) (ha : a ∈ C) :
      (fiber G C (lows H \ C) a).card ≤ 2 := by
    have hclique : G.IsClique (fiber G C (lows H \ C) a : Set (Fin 67)) := by
      intro x hx y hy hxy
      by_contra hNA
      let I := insert x (insert y (C.erase a))
      obtain ⟨hI, hSize⟩ := swap_two hC ha
        (fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2)
        (fiber_private hy (mem_sdiff.mp (mem_filter.mp hy).1).2) hxy hNA
      change G.IsIndepSet I at hI
      change I.card = C.card + 1 at hSize
      have hI8 : I.card = 8 := by omega
      have hIL : I ⊆ lows H := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact (mem_sdiff.mp (mem_filter.mp hx).1).1
        rcases mem_insert.mp hz with rfl | hz
        · exact (mem_sdiff.mp (mem_filter.mp hy).1).1
        · exact hCL (mem_of_mem_erase hz)
      have hRetain : 5 ≤ bareContacts G I u := by
        have hsub : C.erase a ⊆ I.filter (Bare G u) := fun z hz =>
          mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz), hOld z (mem_of_mem_erase hz)⟩
        have := card_le_card hsub
        rw [card_erase_of_mem ha, hC7] at this
        change 5 ≤ (I.filter (Bare G u)).card
        omega
      exact thirteen_ten_low_eight_not_retain_five hG hNo14 hAlpha hLow hB hI hI8 hIL hu hRetain
    exact fiber_card_le_two hG hclique
  have hPrivLow : (oneContact G C (lows H \ C)).card ≤ 14 := by
    rw [← sum_fiber_sizes G C (lows H \ C)]
    have h := sum_le_sum (s := C) (fun a ha => hFiberLe a ha)
    simpa [hC7] using h
  -- incidence count from `C` into `lows H \ C`
  have hOcard : (lows H \ C).card = 47 := by
    rw [card_sdiff_of_subset hCL, hLowsCard, hC7]
  have hDom1 (w : Fin 67) (hw : w ∈ lows H \ C) : 1 ≤ ordinaryContacts G C w := by
    obtain ⟨c, hc, hadj⟩ := hDomLows w (mem_sdiff.mp hw).1 (mem_sdiff.mp hw).2
    exact card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, hadj⟩⟩
  have hSwapC : (∑ c ∈ C, ordinaryContacts G (lows H \ C) c) =
      ∑ w ∈ lows H \ C, ordinaryContacts G C w := by
    calc (∑ c ∈ C, ordinaryContacts G (lows H \ C) c)
        = ∑ c ∈ C, ((lows H \ C).bipartiteAbove G.Adj c).card := by
          simp [ordinaryContacts, bipartiteAbove]
      _ = ∑ w ∈ lows H \ C, (C.bipartiteBelow G.Adj w).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = ∑ w ∈ lows H \ C, ordinaryContacts G C w := by
          apply sum_congr rfl
          intro w _
          change (C.bipartiteBelow G.Adj w).card = (C.filter (G.Adj w)).card
          congr 1
          ext a
          simp [G.adj_comm w a]
  have hLower : 80 ≤ ∑ w ∈ lows H \ C, ordinaryContacts G C w := by
    have hPsub : oneContact G C (lows H \ C) ⊆ lows H \ C := filter_subset _ _
    have hsplit : (∑ w ∈ lows H \ C, ordinaryContacts G C w) =
        (∑ w ∈ oneContact G C (lows H \ C), ordinaryContacts G C w) +
          (∑ w ∈ (lows H \ C) \ oneContact G C (lows H \ C), ordinaryContacts G C w) := by
      rw [← sum_sdiff hPsub, add_comm]
    have hPbound : (oneContact G C (lows H \ C)).card ≤
        ∑ w ∈ oneContact G C (lows H \ C), ordinaryContacts G C w := by
      have h := sum_le_sum (s := oneContact G C (lows H \ C)) (fun w hw => hDom1 w (hPsub hw))
      simpa using h
    have hNPbound : 2 * ((lows H \ C) \ oneContact G C (lows H \ C)).card ≤
        ∑ w ∈ (lows H \ C) \ oneContact G C (lows H \ C), ordinaryContacts G C w := by
      have h2 (w : Fin 67) (hw : w ∈ (lows H \ C) \ oneContact G C (lows H \ C)) :
          2 ≤ ordinaryContacts G C w := by
        change 2 ≤ (C.filter (G.Adj w)).card
        have hmem := mem_sdiff.mp hw
        have hne : (C.filter (G.Adj w)).card ≠ 1 := fun h =>
          hmem.2 (mem_filter.mpr ⟨hmem.1, h⟩)
        have h1 : 1 ≤ (C.filter (G.Adj w)).card := hDom1 w hmem.1
        omega
      have h := sum_le_sum (s := (lows H \ C) \ oneContact G C (lows H \ C))
        (fun w hw => h2 w hw)
      simpa [Nat.mul_comm] using h
    have hNPcard : ((lows H \ C) \ oneContact G C (lows H \ C)).card =
        (lows H \ C).card - (oneContact G C (lows H \ C)).card :=
      card_sdiff_of_subset hPsub
    have hPle47 : (oneContact G C (lows H \ C)).card ≤ 47 := by
      rw [← hOcard]; exact card_le_card hPsub
    have hNPcard' : ((lows H \ C) \ oneContact G C (lows H \ C)).card +
        (oneContact G C (lows H \ C)).card = 47 := by omega
    rw [hsplit]
    omega
  -- convert low contacts of anchors into the low part of the degree sum
  have hSameLow (c : Fin 67) (hc : c ∈ C) :
      ordinaryContacts G (lows H) c = ordinaryContacts G (lows H \ C) c := by
    change ((lows H).filter (G.Adj c)).card = ((lows H \ C).filter (G.Adj c)).card
    congr 1
    ext z
    constructor
    · intro hz
      obtain ⟨hzL, hzc⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzL, ?_⟩, hzc⟩
      intro hzC
      by_cases hzc_eq : z = c
      · exact G.irrefl (hzc_eq ▸ hzc)
      · exact hC hc hzC (fun h => hzc_eq h.symm) hzc
    · intro hz
      obtain ⟨hzO, hzc⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨(mem_sdiff.mp hzO).1, hzc⟩
  have hSumSame : (∑ c ∈ C, ordinaryContacts G (lows H) c) =
      ∑ c ∈ C, ordinaryContacts G (lows H \ C) c :=
    sum_congr rfl (fun c hc => hSameLow c hc)
  have hLowContacts : 80 ≤ ∑ c ∈ C, ordinaryContacts G (lows H) c := by
    rw [hSumSame, hSwapC]
    exact hLower
  have hDegreeCap (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hDegSplit : (∑ c ∈ C, ordinaryContacts G (lows H) c) +
      (∑ c ∈ C, ordinaryContacts G H c) = ∑ c ∈ C, G.degree c := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    simpa [ordinaryContacts, lows] using
      Erdos151.Order67.ordinary_degree_high_low_partition G H c
  have hDegBound : (∑ c ∈ C, G.degree c) ≤ 91 := by
    have h := sum_le_sum (s := C) (fun c _ => hDegreeCap c)
    simpa [hC7] using h
  have hHighContacts : (∑ c ∈ C, ordinaryContacts G H c) ≤ 11 := by omega
  have hSwapH : (∑ c ∈ C, ordinaryContacts G H c) = ∑ v ∈ H, ordinaryContacts G C v := by
    calc (∑ c ∈ C, ordinaryContacts G H c)
        = ∑ c ∈ C, (H.bipartiteAbove G.Adj c).card := by
          simp [ordinaryContacts, bipartiteAbove]
      _ = ∑ v ∈ H, (C.bipartiteBelow G.Adj v).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = ∑ v ∈ H, ordinaryContacts G C v := by
          apply sum_congr rfl
          intro v _
          change (C.bipartiteBelow G.Adj v).card = (C.filter (G.Adj v)).card
          congr 1
          ext a
          simp [G.adj_comm v a]
  have hUC : ordinaryContacts G C u = 7 := by
    change (C.filter (G.Adj u)).card = 7
    rw [filter_eq_self.mpr (fun v hv => (hOld v hv).1), hC7]
  have hOtherSum : (∑ v ∈ H.erase u, ordinaryContacts G C v) ≤ 4 := by
    have hsplit := sum_erase_add H (ordinaryContacts G C) hu
    rw [hSwapH] at hHighContacts
    rw [← hsplit, hUC] at hHighContacts
    omega
  -- at least eight highs miss `C`
  have hMcard : 8 ≤ ((H.erase u).filter (fun v => ordinaryContacts G C v = 0)).card := by
    have hpart := card_filter_add_card_filter_not (s := H.erase u)
      (p := fun v => 0 < ordinaryContacts G C v)
    have hMeq : (H.erase u).filter (fun v => ¬ 0 < ordinaryContacts G C v) =
        (H.erase u).filter (fun v => ordinaryContacts G C v = 0) := by
      apply filter_congr
      intro v _
      omega
    rw [hMeq] at hpart
    have hscard : (H.erase u).card = 12 := by rw [card_erase_of_mem hu, hH]
    have hPle : ((H.erase u).filter (fun v => 0 < ordinaryContacts G C v)).card ≤ 4 := by
      have hle : (∑ v ∈ (H.erase u).filter (fun v => 0 < ordinaryContacts G C v),
            ordinaryContacts G C v) ≤ ∑ v ∈ H.erase u, ordinaryContacts G C v :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      have hge : ((H.erase u).filter (fun v => 0 < ordinaryContacts G C v)).card ≤
          ∑ v ∈ (H.erase u).filter (fun v => 0 < ordinaryContacts G C v),
            ordinaryContacts G C v := by
        have h := sum_le_sum (s := (H.erase u).filter (fun v => 0 < ordinaryContacts G C v))
          (fun v hv => Nat.succ_le_of_lt (mem_filter.mp hv).2)
        simpa using h
      omega
    omega
  -- two nonadjacent highs both missing `C`
  have hNotClique : ¬ ∀ v ∈ (H.erase u).filter (fun v => ordinaryContacts G C v = 0),
      ∀ w ∈ (H.erase u).filter (fun v => ordinaryContacts G C v = 0), v ≠ w → G.Adj v w := by
    intro hcl
    obtain ⟨T, hTM, hT4⟩ := exists_subset_card_eq
      (s := (H.erase u).filter (fun v => ordinaryContacts G C v = 0))
      (show 4 ≤ _ by omega)
    have hT : G.IsNClique 4 T :=
      ⟨fun a ha b hb hne => hcl a (hTM ha) b (hTM hb) hne, hT4⟩
    exact hG T hT
  push Not at hNotClique
  obtain ⟨x, hxM, y, hyM, hxy, hNA⟩ := hNotClique
  have hxH : x ∈ H := mem_of_mem_erase (mem_filter.mp hxM).1
  have hyH : y ∈ H := mem_of_mem_erase (mem_filter.mp hyM).1
  have hxZero : ordinaryContacts G C x = 0 := (mem_filter.mp hxM).2
  have hyZero : ordinaryContacts G C y = 0 := (mem_filter.mp hyM).2
  have hxMiss : ∀ c ∈ C, ¬ G.Adj x c := by
    intro c hc hAdj
    have : 0 < ordinaryContacts G C x := card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, hAdj⟩⟩
    omega
  have hyMiss : ∀ c ∈ C, ¬ G.Adj y c := by
    intro c hc hAdj
    have : 0 < ordinaryContacts G C y := card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, hAdj⟩⟩
    omega
  have hxNotC : x ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hxH
  have hyNotC : y ∉ C := fun h => (mem_sdiff.mp (hCL h)).2 hyH
  have hxNotInsert : x ∉ insert y C := by
    intro h
    rcases mem_insert.mp h with h | h
    · exact hxy h
    · exact hxNotC h
  have hI : G.IsIndepSet (insert x (insert y C) : Finset (Fin 67)) := by
    have hyC : G.IsIndepSet (insert y C : Finset (Fin 67)) :=
      indep_insert_of_misses hC (fun c hc => hyMiss c hc)
    exact indep_insert_of_misses hyC (by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hNA
      · exact hxMiss z hz)
  have hI9 : (insert x (insert y C)).card = 9 := by
    rw [card_insert_of_notMem hxNotInsert, card_insert_of_notMem hyNotC, hC7]
  have hISub : (insert x (insert y C)) ∩ H ⊆ {x, y} := by
    intro z hz
    obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzI with rfl | hzI
    · exact mem_insert_self _ _
    rcases mem_insert.mp hzI with rfl | hzI
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact absurd hzH ((mem_sdiff.mp (hCL hzI)).2)
  have hIwidth : ((insert x (insert y C)) ∩ H).card ≤ 2 := by
    have h2 : ({x, y} : Finset (Fin 67)).card = 2 := by
      rw [card_insert_of_notMem (by simpa using hxy), card_singleton]
    have := card_le_card hISub
    omega
  have hIcard9 : ((insert x (insert y C)) \ H).card +
      ((insert x (insert y C)) ∩ H).card = 9 := by
    rw [card_sdiff_add_card_inter]; exact hI9
  have hB9 : (∑ v ∈ insert x (insert y C), bareDegree G v) ≤ 51 := by
    have hSum := thirteen_ten_bare_sum_le_width hLow hB (insert x (insert y C))
    omega
  have hNonlocal : ¬ OrdinaryLocal G (insert x (insert y C)) := by
    intro hLoc
    have hFloor := effective_floor_at_local_nine hG hNo14 hI hLoc hI9
    have hEffLe := thirteen_ten_effective_le_bare_sum hI
    have h52 : 52 ≤ ∑ v ∈ insert x (insert y C), bareDegree G v := le_trans hFloor hEffLe
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
  have hK10 : K.card = 10 := by rw [hStep.size, hI9]
  have hKlocal : OrdinaryLocal G K :=
    ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloorK := effective_floor_at_local_ten hG hNo14 hK hKlocal hK10
  have hWidthK : (K ∩ H).card ≤ 4 := by
    have := AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  have hcardK : (K \ H).card + (K ∩ H).card = 10 := by
    rw [card_sdiff_add_card_inter]; exact hK10
  have hBK : (∑ v ∈ K, bareDegree G v) ≤ 62 := by
    have hSum := thirteen_ten_bare_sum_le_width hLow hB K
    omega
  have hEffLeK := thirteen_ten_effective_le_bare_sum hK
  have h63 : 63 ≤ ∑ v ∈ K, bareDegree G v := le_trans hFloorK hEffLeK
  omega

#print axioms ten_spokes_le_six_of_thirteen_highs_of_bare_le_eight

end

end Erdos151.Order67.ElevenHighThirteen
