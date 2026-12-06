import Order67TwelveHighElevenIsolatedRanks
import Order67DominatingEightPrivate

/-! Eight-spoke highs are impossible at independence eleven and twelve highs. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes bare_grade_spoke_split)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.grade_eleven_class_le_three (c : Context G H)
    (ha : 1 ≤ (isolates G H).card) :
    (H.filter fun v => bareDegree G v = 11).card ≤ 3 := by
  let A := isolates G H
  let T := H.filter fun v => bareDegree G v = 11
  have hCut (v : Fin 67) (hv : v ∈ T) : 8 ≤ ((H.filter (Bare G v))).card := by
    have hGrade := (mem_filter.mp hv).2
    have hSpoke := (c.grade_eleven_after_isolation (mem_filter.mp hv).1 hGrade).2
    have hSplit := bare_grade_spoke_split (G := G) (H := H) v
    change 8 ≤ bareContacts G H v
    omega
  have hNoEdge (v w : Fin 67) (hv : v ∈ T) (hw : w ∈ T) : ¬ Bare G v w := by
    intro hEdge
    have hDis : Disjoint (H.filter (Bare G v)) (H.filter (Bare G w)) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hEdge.2 ⟨x, (mem_filter.mp hx).2.1.symm, (mem_filter.mp hy).2.1.symm⟩
    have hSize := card_le_card (union_subset (filter_subset (Bare G v) H) (filter_subset (Bare G w) H))
    rw [card_union_of_disjoint hDis, c.twelve] at hSize
    have := hCut v hv
    have := hCut w hw
    omega
  by_cases hEmpty : T = ∅
  · simp [show (H.filter fun v => bareDegree G v = 11) = T from rfl, hEmpty]
  · obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hEmpty
    have hSub : H.filter (Bare G v) ⊆ H \ (A ∪ T) := by
      intro w hw
      obtain ⟨hwH, hBare⟩ := mem_filter.mp hw
      exact mem_sdiff.mpr ⟨hwH, fun h => (mem_union.mp h).elim
        (fun hwA => c.isolate_no_high_edge hwA (mem_filter.mp hv).1 hBare.1.symm)
        (fun hwT => hNoEdge v w hv hwT hBare)⟩
    have hAT : Disjoint A T := by
      apply Finset.disjoint_left.mpr
      intro w hwA hwT
      have hGrade := c.isolate_grade hwA
      have hEleven := (mem_filter.mp hwT).2
      omega
    have hCount := card_le_card hSub
    rw [card_sdiff_of_subset (union_subset isolates_subset (filter_subset _ _)),
      card_union_of_disjoint hAT, c.twelve] at hCount
    have hEight := hCut v hv
    change T.card ≤ 3
    change 1 ≤ A.card at ha
    omega

open Classical in
private theorem private_holders_except_bounded {I T : Finset (Fin 67)} (hK4 : G.CliqueFree 4)
    (hCliques : ∀ a ∈ I, ∀ x y, OrdinaryPrivateAt G I a x → OrdinaryPrivateAt G I a y →
      x ∉ T → y ∉ T → x ≠ y → G.Adj x y) :
    ((univ \ I).filter (fun x => (I.filter (G.Adj x)).card = 1)).card ≤ 2 * I.card + T.card := by
  let F := (univ \ I).filter fun x => (I.filter (G.Adj x)).card = 1
  let E := F \ T
  let R := OrdinaryPrivateAt G I
  have hCap (a : Fin 67) (ha : a ∈ I) : (E.bipartiteAbove R a).card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨W, hSub, hCard⟩ := exists_subset_card_eq (show 3 ≤ (E.bipartiteAbove R a).card from hLarge)
    have hR (x : Fin 67) (hx : x ∈ W) := ((mem_bipartiteAbove R).mp (hSub hx)).2
    have hNot (x : Fin 67) (hx : x ∈ W) := (mem_sdiff.mp ((mem_bipartiteAbove R).mp (hSub hx)).1).2
    have hTriangle : G.IsNClique 3 W :=
      ⟨fun x hx y hy hne => hCliques a ha x y (hR x hx) (hR y hy) (hNot x hx) (hNot y hy) hne, hCard⟩
    exact hK4 _ (hTriangle.insert (a := a) fun x hx => (hR x hx).2.1.symm)
  have hHas (x : Fin 67) (hx : x ∈ E) : 1 ≤ (I.bipartiteBelow R x).card := by
    obtain ⟨hxOut, hxOne⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    obtain ⟨a, hA⟩ := card_eq_one.mp hxOne
    have ha : a ∈ I.filter (G.Adj x) := by rw [hA]; simp
    refine card_pos.mpr ⟨a, (mem_bipartiteBelow R).mpr
      ⟨(mem_filter.mp ha).1, (mem_sdiff.mp hxOut).2, (mem_filter.mp ha).2, ?_⟩⟩
    intro y hy hne hyAdj
    have hy' : y ∈ I.filter (G.Adj x) := mem_filter.mpr ⟨hy, hyAdj⟩
    rw [hA] at hy'
    exact hne (mem_singleton.mp hy')
  have hGrant := sum_le_sum (s := E) hHas
  rw [sum_const, smul_eq_mul, mul_one, ← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at hGrant
  have hUpper := sum_le_sum (s := I) hCap
  rw [sum_const, smul_eq_mul] at hUpper
  have hPart := card_sdiff_add_card_inter F T
  have hLeft : E.card ≤ I.card * 2 := hGrant.trans hUpper
  have hOver : (F ∩ T).card ≤ T.card := card_le_card inter_subset_right
  change F.card ≤ 2 * I.card + T.card
  change E.card + (F ∩ T).card = F.card at hPart
  omega

open Classical in
theorem Context.no_eight_spoke_high (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) : False := by
  let C := (lows H).filter (Bare G u)
  let T := H.filter fun v => bareDegree G v = 11
  have huA : u ∈ isolates G H := mem_filter.mpr ⟨hu, hu8⟩
  have hT : T.card ≤ 3 := c.grade_eleven_class_le_three (card_pos.mpr ⟨u, huA⟩)
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hLow (v : Fin 67) (hv : v ∈ C) : v ∉ H := (mem_sdiff.mp (mem_filter.mp hv).1).2
  have hBare (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  have hRetain {B J : Finset (Fin 67)} (hBC : B ⊆ C) (hBJ : B ⊆ J) :
      B.card ≤ bareContacts G (J \ H) u := card_le_card (show B ⊆ (J \ H).filter (Bare G u) from
        fun v hv => mem_filter.mpr ⟨mem_sdiff.mpr ⟨hBJ hv, hLow v (hBC hv)⟩, hBare v (hBC hv)⟩)
  have hDom (x : Fin 67) (hx : x ∉ C) : ∃ a ∈ C, G.Adj x a := by
    by_contra! hMiss
    let J := insert x C
    have hJ : G.IsIndepSet J := indep_insert_of_misses hC hMiss
    have hJ9 : J.card = 9 := by change (insert x C).card = 9; rw [card_insert_of_notMem hx, hC8]
    have hOne : J ∩ H ⊆ {x} := fun v hv => mem_singleton.mpr
      ((mem_insert.mp (mem_inter.mp hv).1).resolve_right (fun h => hLow v h (mem_inter.mp hv).2))
    have hWidth : (J ∩ H).card ≤ 1 := by simpa using card_le_card hOne
    have hKeep := hRetain (B := C) (J := J) Subset.rfl (fun _ hv => mem_insert_of_mem hv)
    have := (c.isolated_nine_width_two_rigidity huA hJ hJ9 (by omega) (by omega)).1
    omega
  have hCliques (a : Fin 67) (ha : a ∈ C) (x y : Fin 67)
      (hx : OrdinaryPrivateAt G C a x) (hy : OrdinaryPrivateAt G C a y)
      (hxT : x ∉ T) (_ : y ∉ T) (hne : x ≠ y) : G.Adj x y := by
    by_contra hMiss
    let B := C.erase a
    let J := insert x (insert y B)
    have hB : G.IsIndepSet B := hC.mono (coe_subset.mpr (erase_subset _ _))
    have hY : G.IsIndepSet (insert y B : Finset (Fin 67)) :=
      indep_insert_of_misses hB fun v hv => hy.2.2 v (mem_erase.mp hv).2 (mem_erase.mp hv).1
    have hJ : G.IsIndepSet J := indep_insert_of_misses hY fun v hv => by
      rcases mem_insert.mp hv with rfl | h
      · exact hMiss
      · exact hx.2.2 v (mem_erase.mp h).2 (mem_erase.mp h).1
    have hB7 : B.card = 7 := by change (C.erase a).card = 7; rw [card_erase_of_mem ha, hC8]
    have hyB : y ∉ B := fun h => hy.1 (erase_subset _ _ h)
    have hxY : x ∉ insert y B := fun h => (mem_insert.mp h).elim hne (fun h => hx.1 (erase_subset _ _ h))
    have hJ9 : J.card = 9 := by
      change (insert x (insert y B)).card = 9
      rw [card_insert_of_notMem hxY, card_insert_of_notMem hyB, hB7]
    have hKeep : B.card ≤ bareContacts G (J \ H) u :=
      hRetain (J := J) (erase_subset a C) (fun _ hv => mem_insert_of_mem (mem_insert_of_mem hv))
    have hPair : J ∩ H ⊆ {x, y} := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvJ with h | h
      · exact mem_insert.mpr (Or.inl h)
      · rcases mem_insert.mp h with h | h
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr h))
        · exact (hLow v (erase_subset _ _ h) hvH).elim
    have hWidth : (J ∩ H).card ≤ 2 := by simpa [hne] using card_le_card hPair
    obtain ⟨hSize, hGrades⟩ := c.isolated_nine_width_two_rigidity huA hJ hJ9 hWidth (by omega)
    have hxH : x ∈ H := by
      by_contra hNot
      have hOne : J ∩ H ⊆ {y} := by
        intro v hv
        exact (mem_insert.mp (hPair hv)).resolve_left fun h => hNot (h ▸ (mem_inter.mp hv).2)
      have hCard : (J ∩ H).card ≤ 1 := by simpa using card_le_card hOne
      omega
    exact hxT (mem_filter.mpr ⟨hxH, hGrades x (mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩)⟩)
  have hDeg (x : Fin 67) (_ : x ∈ C) : G.degree x ≤ 13 := by
    simpa using c.no14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.fourFree x)
  have hCount := dominating_eight_private_holders hC8 hC (fun h => G.irrefl (hBare u h).1)
    hDom (fun v hv => (hBare v hv).1) hDeg
  have hCap := private_holders_except_bounded (T := T) c.fourFree hCliques
  omega

#print axioms Context.no_eight_spoke_high

end Erdos151.Order67.TwelveHighEleven
