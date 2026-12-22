import Order67FourFiveEighteenEdge49Widths

/-! A graph on eighteen vertices with 49 edges and the `(4,5)` Ramsey
constraints has minimum degree at least five. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private def degreeFourLinkFlip : Fin 4 ≃ Fin 4 :=
  (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap 1 3)

private theorem degreeFourLinkFlip_checked :
    (∀ i : Fin 4, (degreeFourLinkFlip i).val < 2 ↔ 2 ≤ i.val) ∧
    (∀ i j : Fin 4, (atlasGraphOfRows #[2, 1, 8, 4]).Adj (degreeFourLinkFlip i) (degreeFourLinkFlip j) ↔
      (atlasGraphOfRows #[2, 1, 8, 4]).Adj i j) := by
  decide +kernel

private theorem degreeFourLink_matching :
    (atlasGraphOfRows (n := 4) #[2, 1, 8, 4]).Adj 0 1 ∧
    (atlasGraphOfRows (n := 4) #[2, 1, 8, 4]).Adj 2 3 ∧
    (∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val → ¬ (atlasGraphOfRows #[2, 1, 8, 4]).Adj i j) := by
  decide +kernel

open Classical in
private theorem edge49_degree_four_oriented_link {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 49)
    (x : Fin 18) (hx : G.degree x = 4) :
    ∃ e : Fin 4 ↪ Fin 18, univ.map e = G.neighborFinset x ∧
      (∀ i j, G.Adj (e i) (e j) ↔ (atlasGraphOfRows #[2, 1, 8, 4]).Adj i j) ∧
      ∀ i, G.degree (e i) = if i.val < 2 then 4 else 5 := by
  obtain ⟨e, hN, hAdj, hd | hd⟩ := eighteen_edge49_degree_four_root_profile hG hGc hEdges x hx
  · exact ⟨e, hN, hAdj, hd⟩
  · let p := degreeFourLinkFlip
    let ep := p.toEmbedding.trans e
    have hUniv : (univ : Finset (Fin 4)).map p.toEmbedding = univ := by
      ext i
      simp only [mem_map, mem_univ, true_and, iff_true]
      exact p.surjective i
    refine ⟨ep, ?_, ?_, ?_⟩
    · rw [show ep = p.toEmbedding.trans e from rfl, ← Finset.map_map, hUniv, hN]
    · intro i j
      exact (hAdj (p i) (p j)).trans (degreeFourLinkFlip_checked.2 i j)
    · intro i
      change G.degree (e (p i)) = if i.val < 2 then 4 else 5
      rw [hd]
      have hp : (p i).val < 2 ↔ 2 ≤ i.val := degreeFourLinkFlip_checked.1 i
      by_cases hi : i.val < 2
      · have hpi : ¬ (p i).val < 2 := fun h => (not_le_of_gt hi) (hp.mp h)
        simp [hi, hpi]
      · have hpi : (p i).val < 2 := hp.mpr (not_lt.mp hi)
        simp [hi, hpi]

private def edge49Lows (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj] : Finset (Fin 18) :=
  univ.filter fun x => G.degree x = 4

private def edge49MarkPair (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj] (x : Fin 18) : Finset (Fin 18) :=
  (G.neighborFinset x).filter fun y => G.degree y = 5

@[simp] private theorem mem_edge49Lows {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj] {x : Fin 18} :
    x ∈ edge49Lows G ↔ G.degree x = 4 := by simp [edge49Lows]

@[simp] private theorem mem_edge49MarkPair {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj] {x a : Fin 18} :
    a ∈ edge49MarkPair G x ↔ G.Adj x a ∧ G.degree a = 5 := by simp [edge49MarkPair, G.mem_neighborFinset]

open Classical in
private theorem edge49_degree_four_link_sets {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 49)
    {x : Fin 18} (hx : x ∈ edge49Lows G) :
    let B := (edge49Lows G).filter (G.Adj x)
    let A := edge49MarkPair G x
    G.IsNClique 2 B ∧ G.IsNClique 2 A ∧ G.neighborFinset x = B ∪ A ∧
      ∀ y ∈ B, ∀ a ∈ A, ¬ G.Adj y a := by
  let B := (edge49Lows G).filter (G.Adj x)
  let A := edge49MarkPair G x
  obtain ⟨e, hN, hAdj, hD⟩ := edge49_degree_four_oriented_link hG hGc hEdges x (mem_edge49Lows.mp hx)
  have hNear (i : Fin 4) : G.Adj x (e i) :=
    (G.mem_neighborFinset _ _).mp (hN ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have hv {y : Fin 18} (hy : G.Adj x y) : ∃ i, e i = y := by
    obtain ⟨i, _, hi⟩ := mem_map.mp (hN.symm ▸ (G.mem_neighborFinset _ _).mpr hy)
    exact ⟨i, hi⟩
  have hB : B = {e 0, e 1} := by
    ext y
    by_cases hy : G.Adj x y
    · obtain ⟨i, rfl⟩ := hv hy
      fin_cases i <;> simp [B, hNear, hD, e.injective.eq_iff]
    · have h0 : y ≠ e 0 := fun h => hy (h.symm ▸ hNear 0)
      have h1 : y ≠ e 1 := fun h => hy (h.symm ▸ hNear 1)
      simp [B, hy, h0, h1]
  have hA : A = {e 2, e 3} := by
    ext y
    by_cases hy : G.Adj x y
    · obtain ⟨i, rfl⟩ := hv hy
      fin_cases i <;> simp [A, hNear, hD, e.injective.eq_iff]
    · have h2 : y ≠ e 2 := fun h => hy (h.symm ▸ hNear 2)
      have h3 : y ≠ e 3 := fun h => hy (h.symm ▸ hNear 3)
      simp [A, hy, h2, h3]
  have hBoth : G.neighborFinset x = B ∪ A := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, rfl⟩ := hv ((G.mem_neighborFinset _ _).mp hy)
      fin_cases i <;> simp [hA, hB]
    · intro hy
      rcases mem_union.mp hy with hyB | hyA
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hyB).2
      · exact (G.mem_neighborFinset _ _).mpr (mem_edge49MarkPair.mp hyA).1
  change G.IsNClique 2 B ∧ G.IsNClique 2 A ∧ G.neighborFinset x = B ∪ A ∧ _
  refine ⟨?_, ?_, hBoth, ?_⟩
  · rw [hB]
    refine ⟨?_, by simp [e.injective.eq_iff]⟩
    simp only [coe_insert, coe_singleton, isClique_pair]
    exact fun _ => (hAdj 0 1).2 degreeFourLink_matching.1
  · rw [hA]
    refine ⟨?_, by simp [e.injective.eq_iff]⟩
    simp only [coe_insert, coe_singleton, isClique_pair]
    exact fun _ => (hAdj 2 3).2 degreeFourLink_matching.2.1
  · intro y hy a ha
    change y ∈ B at hy
    change a ∈ A at ha
    rw [hB] at hy
    rw [hA] at ha
    simp only [mem_insert, mem_singleton] at hy ha
    rcases hy with rfl | rfl <;> rcases ha with rfl | rfl
    · exact fun h => degreeFourLink_matching.2.2 0 2 (by decide) (by decide) ((hAdj _ _).1 h)
    · exact fun h => degreeFourLink_matching.2.2 0 3 (by decide) (by decide) ((hAdj _ _).1 h)
    · exact fun h => degreeFourLink_matching.2.2 1 2 (by decide) (by decide) ((hAdj _ _).1 h)
    · exact fun h => degreeFourLink_matching.2.2 1 3 (by decide) (by decide) ((hAdj _ _).1 h)

open Classical in
private theorem edge49_degree_four_far_min {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {x y : Fin 18}
    (hx : G.degree x = 4) (hy : y ∈ Gᶜ.neighborFinset x) :
    4 ≤ ((Gᶜ.neighborFinset x).filter (G.Adj y)).card := by
  let S := Gᶜ.neighborFinset x
  let W := S.filter (Gᶜ.Adj y)
  have hS : S.card = 13 := by
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hx]
  have hW := card_le_eight_of_independent_two (T := W) hG (fun J hJW hJI => by
    by_contra! hBig
    obtain ⟨T, hTJ, hSize⟩ := exists_subset_card_eq (show 3 ≤ J.card by omega)
    have hT : Gᶜ.IsNClique 3 T := ⟨by
      simpa only [isClique_compl] using hJI.mono (coe_subset.mpr hTJ), hSize⟩
    have hTW := hTJ.trans hJW
    have hCl := hT.insert (a := y) fun w hw => (mem_filter.mp (hTW hw)).2
    have hSub : insert y T ⊆ S := insert_subset hy fun w hw => (mem_filter.mp (hTW hw)).1
    have hSmall := four_five_root_nonneighbors_independence_le_three hGc x hSub
      (by simpa only [isClique_compl] using hCl.1)
    rw [hCl.2] at hSmall
    omega)
  have hPart : S.filter (fun z => ¬ G.Adj y z) = insert y W := by
    ext z
    by_cases hz : z = y
    · subst z
      simp
      exact hy
    · have hne : y ≠ z := Ne.symm hz
      simp [W, hz, hne, compl_adj]
  have hyW : y ∉ W := by simp [W]
  have hCount := card_filter_add_card_filter_not (s := S) (G.Adj y)
  rw [hPart, card_insert_of_notMem hyW, hS] at hCount
  change 4 ≤ (S.filter (G.Adj y)).card
  omega

open Classical in
private theorem edge49_degree_four_far_exhausts {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {x y : Fin 18}
    (hx : G.degree x = 4) (hy : y ∈ Gᶜ.neighborFinset x) {K : Finset (Fin 18)}
    (hK : K ⊆ G.neighborFinset y) (hOutside : Disjoint K (Gᶜ.neighborFinset x))
    (hDegree : G.degree y ≤ K.card + 4) :
    K ∪ (Gᶜ.neighborFinset x).filter (G.Adj y) = G.neighborFinset y := by
  have hMin := edge49_degree_four_far_min hG hGc hx hy
  apply eq_of_subset_of_card_le (union_subset hK (fun a ha =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp ha).2))
  rw [G.card_neighborFinset_eq_degree, card_union_of_disjoint
    (hOutside.mono_right (filter_subset _ _))]
  omega

open Classical in
private theorem edge49_degree_four_low_triangle {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 49)
    {x : Fin 18} (hx : x ∈ edge49Lows G) :
    ∃ T ⊆ edge49Lows G, x ∈ T ∧ G.IsNClique 3 T ∧
      ∀ u ∈ T, ∀ y ∈ edge49Lows G, G.Adj u y → y ∈ T := by
  let B := (edge49Lows G).filter (G.Adj x)
  let T := insert x B
  have hB := (edge49_degree_four_link_sets hG hGc hEdges hx).1
  have hT : G.IsNClique 3 T := hB.insert (a := x) fun y hy => (mem_filter.mp hy).2
  have hTL : T ⊆ edge49Lows G := insert_subset hx (filter_subset _ _)
  refine ⟨T, hTL, mem_insert_self _ _, hT, ?_⟩
  intro u hu y hy huy
  have hSub : T.erase u ⊆ (edge49Lows G).filter (G.Adj u) := fun v hv =>
    mem_filter.mpr ⟨hTL (mem_of_mem_erase hv), hT.1 hu (mem_of_mem_erase hv) (mem_erase.mp hv).1.symm⟩
  have hCard := (edge49_degree_four_link_sets hG hGc hEdges (hTL hu)).1.2
  have hEq := eq_of_subset_of_card_le hSub (by rw [hCard, card_erase_of_mem hu, hT.2])
  exact mem_of_mem_erase (hEq.symm ▸ mem_filter.mpr ⟨hy, huy⟩)

open Classical in
/-- Each degree-five neighbor of a degree-four vertex has a unique such neighbor. -/
private theorem edge49_mark_unique_owner {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 49)
    {x y a : Fin 18} (hx : x ∈ edge49Lows G) (hy : y ∈ edge49Lows G)
    (ha : a ∈ edge49MarkPair G x) (hay : G.Adj y a) : x = y := by
  by_contra hne
  by_cases hxy : G.Adj x y
  · exact (edge49_degree_four_link_sets hG hGc hEdges hx).2.2.2 y
      (mem_filter.mpr ⟨hy, hxy⟩) a ha hay
  · have hyS : y ∈ Gᶜ.neighborFinset x :=
      (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨hne, hxy⟩)
    have hY := edge49_degree_four_far_exhausts hG hGc (mem_edge49Lows.mp hx) hyS
      (K := ∅) (empty_subset _) (by simp) (by rw [mem_edge49Lows.mp hy]; simp)
    have haS : a ∈ Gᶜ.neighborFinset x := by
      have haY := (G.mem_neighborFinset _ _).mpr hay
      rw [← hY, empty_union] at haY
      exact (mem_filter.mp haY).1
    exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp haS)).2 (mem_edge49MarkPair.mp ha).1

open Classical in
/-- At exactly 49 edges, every vertex has degree at least five. -/
theorem eighteen_edge49_min_degree_ge_five {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 49)
    (v : Fin 18) : 5 ≤ G.degree v := by
  by_contra! hLow
  have hv : G.degree v = 4 := by
    have := eighteen_edge49_min_degree_ge_four hG hGc hEdges.le v
    omega
  let L := edge49Lows G
  let A := edge49MarkPair G
  let M := L.biUnion A
  let V := L ∪ M
  let R := (univ : Finset (Fin 18)) \ V
  have hvL : v ∈ L := mem_edge49Lows.mpr hv
  have hA {x : Fin 18} (hx : x ∈ L) : G.IsNClique 2 (A x) :=
    (edge49_degree_four_link_sets hG hGc hEdges.le hx).2.1
  have hUnique {x y a : Fin 18} (hx : x ∈ L) (hy : y ∈ L) (ha : a ∈ A x)
      (hay : G.Adj y a) : x = y := edge49_mark_unique_owner hG hGc hEdges.le hx hy ha hay
  have hDisA {x y : Fin 18} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : Disjoint (A x) (A y) :=
    disjoint_left.mpr fun _ hax hay => hne (hUnique hx hy hax (mem_edge49MarkPair.mp hay).1)
  have hM : M.card = 2 * L.card := by
    change (L.biUnion A).card = _
    rw [card_biUnion (fun x hx y hy hne => hDisA hx hy hne)]
    rw [sum_congr rfl (fun x hx => (hA hx).2), sum_const, smul_eq_mul, Nat.mul_comm]
  have hMarked {a : Fin 18} (ha : a ∈ M) : G.degree a = 5 := by
    obtain ⟨x, _, hax⟩ := mem_biUnion.mp ha
    exact (mem_edge49MarkPair.mp hax).2
  have hLM : Disjoint L M := disjoint_left.mpr fun _ hx hm => by
    have h4 := mem_edge49Lows.mp hx
    have h5 := hMarked hm
    omega
  have hV : V.card = 3 * L.card := by
    change (L ∪ M).card = _
    rw [card_union_of_disjoint hLM, hM]
    omega
  have hSmall : L.card ≤ 6 := by
    have h := card_le_card (subset_univ V)
    rw [card_univ, Fintype.card_fin, hV] at h
    omega
  obtain ⟨T, hTL, hvT, hT, hTclosed⟩ := edge49_degree_four_low_triangle hG hGc hEdges.le hvL
  change T ⊆ L at hTL
  have hAtLeast := card_le_card hTL
  rw [hT.2] at hAtLeast
  have hL : L.card = 3 := by
    by_contra hne
    have hRest : 0 < (L \ T).card := by rw [card_sdiff_of_subset hTL, hT.2]; omega
    obtain ⟨w, hw⟩ := card_pos.mp hRest
    obtain ⟨hwL, hwT⟩ := mem_sdiff.mp hw
    obtain ⟨U, hUL, hwU, hU, _⟩ := edge49_degree_four_low_triangle hG hGc hEdges.le hwL
    change U ⊆ L at hUL
    have hTU : Disjoint T U := by
      apply Finset.disjoint_left.mpr
      intro u huT huU
      by_cases heq : u = w
      · exact hwT (heq ▸ huT)
      · exact hwT (hTclosed u huT w hwL (hU.1 huU hwU heq))
    have hSix := card_le_card (union_subset hTL hUL)
    rw [card_union_of_disjoint hTU, hT.2, hU.2] at hSix
    have hFull : V = univ := eq_of_subset_of_card_le (subset_univ V) (by
      rw [hV, card_univ, Fintype.card_fin]; omega)
    have hTotal := G.sum_degrees_eq_twice_card_edges
    rw [← hFull, show V = L ∪ M from rfl, sum_union hLM, hEdges,
      sum_congr rfl (fun _ hx => mem_edge49Lows.mp hx), sum_congr rfl (fun _ hx => hMarked hx),
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, hM] at hTotal
    omega
  have hLclique : G.IsClique (L : Set (Fin 18)) := by
    have hEq : T = L := eq_of_subset_of_card_le hTL (by rw [hT.2, hL])
    exact hEq ▸ hT.1
  have hR : R.card = 9 := by
    change ((univ : Finset (Fin 18)) \ V).card = _
    rw [card_sdiff_of_subset (subset_univ V), card_univ, Fintype.card_fin, hV, hL]
  have hMarkM {x a : Fin 18} (hx : x ∈ L) (ha : a ∈ A x) : a ∈ M := mem_biUnion.mpr ⟨x, hx, ha⟩
  have hNotR {a : Fin 18} (ha : a ∈ M) : a ∉ R := fun h => (mem_sdiff.mp h).2 (mem_union_right L ha)
  have hLowNotR {x : Fin 18} (hx : x ∈ L) : x ∉ R := fun h => (mem_sdiff.mp h).2 (mem_union_left M hx)
  have hLowMissR {x r : Fin 18} (hx : x ∈ L) (hr : r ∈ R) : ¬ G.Adj x r := by
    intro h
    have hrN := (G.mem_neighborFinset _ _).mpr h
    rw [(edge49_degree_four_link_sets hG hGc hEdges.le hx).2.2.1] at hrN
    rcases mem_union.mp hrN with hLowR | hAR
    · exact hLowNotR (mem_filter.mp hLowR).1 hr
    · exact hNotR (hMarkM hx hAR) hr
  have hAcross {x y a b : Fin 18} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y)
      (ha : a ∈ A x) (hb : b ∈ A y) : ¬ G.Adj a b := by
    intro hab
    have hna : ¬ G.Adj y a := fun h => hne (hUnique hx hy ha h)
    have hya : y ≠ a := by
      intro heq
      have h4 := mem_edge49Lows.mp hy
      have h5 := (mem_edge49MarkPair.mp ha).2
      rw [heq] at h4
      omega
    let F := Gᶜ.neighborFinset y
    have haF : a ∈ F := (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨hya, hna⟩)
    have hxF : x ∉ F := fun h => ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp h)).2
      (hLclique hy hx hne.symm)
    have habF := edge49_degree_four_far_exhausts hG hGc (mem_edge49Lows.mp hy) haF
      (K := {x}) (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr (mem_edge49MarkPair.mp ha).1.symm))
      (disjoint_left.mpr (by intro z hz; rw [mem_singleton.mp hz]; exact hxF))
      (by rw [(mem_edge49MarkPair.mp ha).2, card_singleton])
    have hbN := (G.mem_neighborFinset _ _).mpr hab
    rw [← habF] at hbN
    rcases mem_union.mp hbN with hbx | hbF
    · have h4 := mem_edge49Lows.mp hx
      have h5 := (mem_edge49MarkPair.mp hb).2
      rw [mem_singleton.mp hbx] at h5
      omega
    · exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp (mem_filter.mp hbF).1)).2
        (mem_edge49MarkPair.mp hb).1
  let W (a : Fin 18) := R.filter (G.Adj a)
  have hWidth {x a : Fin 18} (hx : x ∈ L) (ha : a ∈ A x) : (W a).card = 3 := by
    let B := insert x ((A x).erase a)
    have hxB : x ∉ (A x).erase a := fun h => (mem_edge49MarkPair.mp (mem_of_mem_erase h)).1.ne rfl
    have hB : B.card = 2 := by rw [card_insert_of_notMem hxB, card_erase_of_mem ha, (hA hx).2]
    have hBW : Disjoint B (W a) := by
      apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨hr, _⟩ := mem_filter.mp hw
      rcases mem_insert.mp hz with rfl | hzA
      · exact hLowNotR hx hr
      · exact hNotR (hMarkM hx (mem_of_mem_erase hzA)) hr
    have hN : G.neighborFinset a = B ∪ W a := by
      ext z
      constructor
      · intro hz
        have haz := (G.mem_neighborFinset _ _).mp hz
        by_cases hzR : z ∈ R
        · exact mem_union_right B (mem_filter.mpr ⟨hzR, haz⟩)
        have hzV : z ∈ V := by simpa [R] using hzR
        rcases mem_union.mp hzV with hzL | hzM
        · have hxz := hUnique hx hzL ha haz.symm
          exact mem_union_left _ (mem_insert.mpr (Or.inl hxz.symm))
        · obtain ⟨y, hy, hzA⟩ := mem_biUnion.mp hzM
          by_cases hxy : x = y
          · subst y
            exact mem_union_left _ (mem_insert_of_mem (mem_erase.mpr ⟨haz.ne.symm, hzA⟩))
          · exact (hAcross hx hy hxy ha hzA haz).elim
      · intro hz
        apply (G.mem_neighborFinset _ _).mpr
        rcases mem_union.mp hz with hzB | hzW
        · rcases mem_insert.mp hzB with rfl | hzA
          · exact (mem_edge49MarkPair.mp ha).1.symm
          · exact (hA hx).1 ha (mem_of_mem_erase hzA) (mem_erase.mp hzA).1.symm
        · exact (mem_filter.mp hzW).2
    have hDegree := G.card_neighborFinset_eq_degree a
    rw [hN, card_union_of_disjoint hBW, hB, (mem_edge49MarkPair.mp ha).2] at hDegree
    omega
  have hThird {x y : Fin 18} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
      ∃ z ∈ L, z ≠ x ∧ z ≠ y := by
    have hCard : ((L.erase x).erase y).card = 1 := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm, hy⟩), card_erase_of_mem hx, hL]
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < ((L.erase x).erase y).card by omega)
    obtain ⟨hzy, hz'⟩ := mem_erase.mp hz
    obtain ⟨hzx, hzL⟩ := mem_erase.mp hz'
    exact ⟨z, hzL, hzx, hzy⟩
  have hDisW {x y a b : Fin 18} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y)
      (ha : a ∈ A x) (hb : b ∈ A y) : Disjoint (W a) (W b) := by
    apply Finset.disjoint_left.mpr
    intro r hra hrb
    obtain ⟨z, hz, hzx, hzy⟩ := hThird hx hy hne
    have haz : ¬ G.Adj z a := fun h => hzx (hUnique hx hz ha h).symm
    have hbz : ¬ G.Adj z b := fun h => hzy (hUnique hy hz hb h).symm
    have hna : z ≠ a := fun e => (disjoint_left.mp hLM hz) (e.symm ▸ hMarkM hx ha)
    have hnb : z ≠ b := fun e => (disjoint_left.mp hLM hz) (e.symm ▸ hMarkM hy hb)
    have hab : a ≠ b := fun e => (disjoint_left.mp (hDisA hx hy hne) ha) (e.symm ▸ hb)
    let P : Finset (Fin 18) := {z, a, b}
    let S := R.erase r
    have hP : P.card = 3 := by simp [P, hna, hnb, hab]
    have hS : S.card = 8 := by rw [card_erase_of_mem (mem_filter.mp hra).1, hR]
    have hPS : Disjoint P S := by
      apply Finset.disjoint_left.mpr
      intro u hu huS
      have huR := mem_of_mem_erase huS
      simp only [P, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hLowNotR hz huR
      · exact hNotR (hMarkM hx ha) huR
      · exact hNotR (hMarkM hy hb) huR
    have hPI : G.IsIndepSet P := by
      have hPair : Gᶜ.IsNClique 2 ({a, b} : Finset (Fin 18)) := by
        refine ⟨?_, card_pair hab⟩
        simp only [coe_insert, coe_singleton, isClique_pair]
        exact fun _ => (G.compl_adj _ _).mpr ⟨hab, hAcross hx hy hne ha hb⟩
      have hZ := hPair.insert (a := z) (by
        intro u hu
        simp only [mem_insert, mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact (G.compl_adj _ _).mpr ⟨hna, haz⟩
        · exact (G.compl_adj _ _).mpr ⟨hnb, hbz⟩)
      simpa only [isClique_compl] using hZ.1
    have hLower := four_five_independent_cut_width hG (R := univ)
      (fun _ _ => four_five_independent_card_le_four hGc) (subset_univ P) (subset_univ S)
      hPS hPI (by omega) (by omega)
    have hSA : (S.filter (G.Adj a)).card = 2 := by
      rw [filter_erase, card_erase_of_mem hra, hWidth hx ha]
    have hSB : (S.filter (G.Adj b)).card = 2 := by
      rw [filter_erase, card_erase_of_mem hrb, hWidth hy hb]
    have hSZ : (S.filter (G.Adj z)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      exact fun u hu => hLowMissR hz (mem_of_mem_erase (mem_filter.mp hu).1) (mem_filter.mp hu).2
    rw [hP, hS, show fourFiveCommonMissCap 3 = 3 by rfl] at hLower
    change 8 - 3 ≤ ∑ u ∈ ({z, a, b} : Finset (Fin 18)), (S.filter (G.Adj u)).card at hLower
    rw [sum_insert (by simp [hna, hnb]), sum_pair hab, hSZ, hSA, hSB] at hLower
    omega
  let U (x : Fin 18) := (A x).biUnion W
  have hDisU {x y : Fin 18} (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) : Disjoint (U x) (U y) := by
    apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨a, ha, hra⟩ := mem_biUnion.mp hr
    obtain ⟨b, hb, hrb⟩ := mem_biUnion.mp hs
    exact (disjoint_left.mp (hDisW hx hy hne ha hb) hra) hrb
  have hUR (x : Fin 18) : U x ⊆ R := fun _ h => by
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp h
    exact (mem_filter.mp ha).1
  have hUlo {x : Fin 18} (hx : x ∈ L) : 3 ≤ (U x).card := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (A x).card by rw [(hA hx).2]; decide)
    exact (hWidth hx ha).symm.le.trans (card_le_card (fun _ hr => mem_biUnion.mpr ⟨a, ha, hr⟩))
  have hUSum : (∑ x ∈ L, (U x).card) ≤ 9 := by
    rw [← card_biUnion (fun x hx y hy hne => hDisU hx hy hne), ← hR]
    apply card_le_card
    intro r hr
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hr
    exact hUR x hx
  have hUeq {x a : Fin 18} (hx : x ∈ L) (ha : a ∈ A x) : U x = W a := by
    apply (eq_of_subset_of_card_le (fun _ hu => mem_biUnion.mpr ⟨a, ha, hu⟩) ?_).symm
    change (U x).card ≤ (W a).card
    rw [hWidth hx ha]
    have hRest := sum_le_sum (s := L.erase x) (fun _ hy => hUlo (mem_of_mem_erase hy))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hL] at hRest
    have hSplit := sum_erase_add (s := L) (fun y => (U y).card) hx
    omega
  obtain ⟨v₁, v₂, hv₁v₂, hvPair⟩ := card_eq_two.mp (hA hvL).2
  have hv₁A : v₁ ∈ A v := by simp [hvPair]
  have hv₂A : v₂ ∈ A v := by simp [hvPair]
  have hUI : G.IsIndepSet (U v) := by
    intro r hr s hs _ hrs
    have hr₁ := (mem_filter.mp (hUeq hvL hv₁A ▸ hr)).2
    have hs₁ := (mem_filter.mp (hUeq hvL hv₁A ▸ hs)).2
    have hr₂ := (mem_filter.mp (hUeq hvL hv₂A ▸ hr)).2
    have hs₂ := (mem_filter.mp (hUeq hvL hv₂A ▸ hs)).2
    exact residual_neighbor_triple_triangle_free hG ((hA hvL).1 hv₁A hv₂A hv₁v₂)
      hr₁ hs₁ ⟨hr₂, hs₂, hrs⟩
  have hU3 : (U v).card = 3 := (congrArg card (hUeq hvL hv₁A)).trans (hWidth hvL hv₁A)
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (L.erase v).card by rw [card_erase_of_mem hvL, hL]; decide)
  obtain ⟨hyne, hyL⟩ := mem_erase.mp hy
  obtain ⟨z, hzL, hzv, hzy⟩ := hThird hvL hyL hyne.symm
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (A y).card by rw [(hA hyL).2]; decide)
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (A z).card by rw [(hA hzL).2]; decide)
  have hab : a ≠ b := fun e => (disjoint_left.mp (hDisA hyL hzL hzy.symm) ha) (e.symm ▸ hb)
  have hMiss {x m : Fin 18} (hx : x ∈ L) (hne : x ≠ v) (hm : m ∈ A x) : ∀ r ∈ U v, Gᶜ.Adj m r := by
    intro r hr
    apply (G.compl_adj _ _).mpr
    refine ⟨fun e => hNotR (hMarkM hx hm) (e.symm ▸ hUR v hr), ?_⟩
    intro h
    have hrU : r ∈ U x := mem_biUnion.mpr ⟨m, hm, mem_filter.mpr ⟨hUR v hr, h⟩⟩
    exact (disjoint_left.mp (hDisU hx hvL hne) hrU) hr
  have hClique : Gᶜ.IsNClique 3 (U v) := ⟨by simpa only [isClique_compl] using hUI, hU3⟩
  have hFour := hClique.insert (a := a) (hMiss hyL hyne ha)
  apply hGc _ (hFour.insert (a := b) ?_)
  intro r hr
  rcases mem_insert.mp hr with rfl | hrU
  · exact (G.compl_adj _ _).mpr ⟨hab.symm, fun h => hAcross hyL hzL hzy.symm ha hb h.symm⟩
  · exact hMiss hzL hzv hb r hrU

end Erdos151.Order67
