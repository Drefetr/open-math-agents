import Order67AtMostThreeHighVerifiedFloors

/-! Rank and ordinary contact lemmas for exactly five high vertices. -/
namespace Erdos151.Order67.AtMostFiveHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

structure Context (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  five : H.card = 5
  highGrade : ∀ v ∈ H, 6 ≤ bareDegree G v
  lowGrade : ∀ v ∉ H, bareDegree G v ≤ 5

abbrev lows (H : Finset (Fin 67)) := univ \ H
abbrev spokes (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) :=
  bareContacts G (lows H) v
abbrev effective (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) :=
  ∑ v ∈ univ \ I, min (bareContacts G I v) 2

open Classical in
theorem Context.degree (c : Context G H) (v : Fin 67) : G.degree v ≤ 13 := by
  simpa using c.no14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G c.fourFree v)

theorem Context.low_size (c : Context G H) : (lows H).card = 62 := by
  simp [lows, card_sdiff, c.five]

theorem Context.high_partition (c : Context G H) (I : Finset (Fin 67)) :
    (H \ I).card + (I ∩ H).card = 5 := by
  rw [inter_comm I H, card_sdiff_add_card_inter, c.five]

theorem low_inter_empty {I : Finset (Fin 67)} (hLow : I ⊆ lows H) : I ∩ H = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun v hv => (mem_sdiff.mp (hLow (mem_inter.mp hv).1)).2
    (mem_inter.mp hv).2

theorem step_high_bound {I J : Finset (Fin 67)} (h : OrdinaryEnlargementStep G I J) :
    (J ∩ H).card ≤ (I ∩ H).card + 2 := by
  have chain : EnlargementChain I J 1 := .step h.size h.lost (.refl J)
  have hCount := enlargement_chain_high_count (H := H) chain
  omega

theorem Context.low_raw_cap (c : Context G H) (hL : I ⊆ lows H) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * I.card := by
  have h := sum_le_sum (s := I) fun v hv => c.lowGrade v (mem_sdiff.mp (hL hv)).2
  simpa [Nat.mul_comm] using h

theorem Context.raw_rank_cap (c : Context G H) :
    (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + G.indepNum * (I ∩ H).card :=
  independent_bare_sum_high_low_cap c.lowGrade (fun v _ => bare_degree_le_independence_number G v)

open Classical in
/-- A shortage of high crossings at an omitted high reduces the effective
budget in the same way as a shortfall in the selected low spokes. -/
theorem Context.effective_shortage_cap (c : Context G H) {s : Nat} (hI : G.IsIndepSet I)
    (hSpokes : ∀ v ∈ I ∩ H, spokes G H v ≤ s) :
    effective G I + (∑ y ∈ H \ I, (2 - bareContacts G (I ∩ H) y)) ≤
      5 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  have hCap := bare_packing_marked_cap (H := H) ∅ hI
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  simp only [notMem_empty, if_false] at hCap
  have hSum : (∑ v ∈ I ∩ H, spokes G H v) ≤ s * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) hSpokes)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) + (∑ y ∈ H \ I, (2 - bareContacts G (I ∩ H) y)) ≤
    5 * (I \ H).card + (∑ v ∈ I ∩ H, spokes G H v) + 2 * (H \ I).card +
    ∑ y ∈ univ \ I, (bareContacts G I y - 2) at hCap
  change (∑ v ∈ I, bareDegree G v) = effective G I +
    ∑ y ∈ univ \ I, (bareContacts G I y - 2) at hRaw
  omega

open Classical in
theorem Context.effective_rank_cap (c : Context G H) {s : Nat} (hI : G.IsIndepSet I)
    (hSpokes : ∀ v ∈ I ∩ H, spokes G H v ≤ s) :
    effective G I ≤ 5 * (I \ H).card + s * (I ∩ H).card + 2 * (H \ I).card := by
  have h := c.effective_shortage_cap hI hSpokes
  omega

open Classical in
abbrev ordinaryContacts (G : SimpleGraph (Fin 67)) (J : Finset (Fin 67)) (v : Fin 67) :=
  (J.filter (G.Adj v)).card

open Classical in
def oneContact (G : SimpleGraph (Fin 67)) (J W : Finset (Fin 67)) : Finset (Fin 67) :=
  W.filter fun x => ordinaryContacts G J x = 1

open Classical in
def fiber (G : SimpleGraph (Fin 67)) (J W : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) :=
  W.filter fun x => J.filter (G.Adj x) = {a}

open Classical in
theorem fiber_contact {J W : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ fiber G J W a) : a ∈ J ∧ G.Adj x a := by
  have he := (mem_filter.mp hx).2
  exact mem_filter.mp (show a ∈ J.filter (G.Adj x) by rw [he]; simp)

open Classical in
theorem fiber_private {J W : Finset (Fin 67)} {a x : Fin 67} (hx : x ∈ fiber G J W a)
    (hxOut : x ∉ J) : OrdinaryPrivateAt G J a x := by
  refine ⟨hxOut, (fiber_contact hx).2, ?_⟩
  intro b hb hne hadj
  have hm : b ∈ J.filter (G.Adj x) := mem_filter.mpr ⟨hb, hadj⟩
  rw [(mem_filter.mp hx).2] at hm
  exact hne (mem_singleton.mp hm)

open Classical in
theorem sum_fiber_sizes (G : SimpleGraph (Fin 67)) (J W : Finset (Fin 67)) :
    (∑ a ∈ J, (fiber G J W a).card) = (oneContact G J W).card := by
  have hDis (a : Fin 67) (_ : a ∈ J) (b : Fin 67) (_ : b ∈ J) (hne : a ≠ b) :
      Disjoint (fiber G J W a) (fiber G J W b) :=
    Finset.disjoint_left.mpr fun _ ha hb =>
      hne (singleton_inj.mp ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))
  have hUnion : J.biUnion (fiber G J W) = oneContact G J W := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, _, hxa⟩ := mem_biUnion.mp hx
      obtain ⟨hxW, he⟩ := mem_filter.mp hxa
      refine mem_filter.mpr ⟨hxW, ?_⟩
      change (J.filter (G.Adj x)).card = 1
      rw [he, card_singleton]
    · intro hx
      obtain ⟨hxW, h1⟩ := mem_filter.mp hx
      obtain ⟨a, he⟩ := card_eq_one.mp h1
      have hxa : x ∈ fiber G J W a := mem_filter.mpr ⟨hxW, he⟩
      exact mem_biUnion.mpr ⟨a, (fiber_contact hxa).1, hxa⟩
  rw [← hUnion, card_biUnion (fun a ha b hb hab => hDis a ha b hb hab)]

open Classical in
theorem swap_one {J : Finset (Fin 67)} {a x : Fin 67}
    (hJ : G.IsIndepSet J) (ha : a ∈ J) (hx : OrdinaryPrivateAt G J a x) :
    G.IsIndepSet (insert x (J.erase a) : Finset (Fin 67)) ∧ (insert x (J.erase a)).card = J.card := by
  have hErase := hJ.mono (coe_subset.mpr (erase_subset a J))
  refine ⟨indep_insert_of_misses hErase (fun v hv =>
    hx.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv)), ?_⟩
  rw [card_insert_of_notMem (fun h => hx.1 (mem_of_mem_erase h)), card_erase_of_mem ha]
  have hPos := card_pos.mpr ⟨a, ha⟩
  omega

open Classical in
theorem swap_two {J : Finset (Fin 67)} {a x y : Fin 67}
    (hJ : G.IsIndepSet J) (ha : a ∈ J)
    (hx : OrdinaryPrivateAt G J a x) (hy : OrdinaryPrivateAt G J a y)
    (hne : x ≠ y) (hMiss : ¬ G.Adj x y) :
    G.IsIndepSet (insert x (insert y (J.erase a)) : Finset (Fin 67)) ∧
      (insert x (insert y (J.erase a))).card = J.card + 1 := by
  have hY := (swap_one hJ ha hy).1
  refine ⟨indep_insert_of_misses hY ?_, ?_⟩
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hMiss
    · exact hx.2.2 v (mem_of_mem_erase hv) (ne_of_mem_erase hv)
  · have hNew : x ∉ insert y (J.erase a) := by simp [hne, hx.1]
    rw [card_insert_of_notMem hNew, (swap_one hJ ha hy).2]

open Classical in
def enlargesIn (G : SimpleGraph (Fin 67)) (J L : Finset (Fin 67)) : Prop :=
  ∃ K ⊆ L, G.IsIndepSet K ∧ K.card = J.card + 1 ∧ (J \ K).card ≤ 1

open Classical in
theorem induced_local_of_no_enlargement {J L : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJL : J ⊆ L) (hNo : ¬ enlargesIn G J L) :
    (∀ x ∈ L \ J, 0 < ordinaryContacts G J x) ∧
      (∀ a ∈ J, G.IsClique (fiber G J (L \ J) a : Set (Fin 67))) := by
  constructor
  · intro x hx
    have hxOut := (mem_sdiff.mp hx).2
    by_contra! hZero
    have hMiss (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x a := by
      intro hadj
      have hPos : 0 < ordinaryContacts G J x := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj⟩⟩
      omega
    have hDiff : J \ insert x J = ∅ := sdiff_eq_empty_iff_subset.mpr (subset_insert x J)
    exact hNo ⟨insert x J, insert_subset (mem_sdiff.mp hx).1 hJL, indep_insert_of_misses hJ hMiss,
      card_insert_of_notMem hxOut, by simp [hDiff]⟩
  · intro a ha x hx y hy hne
    by_contra hMiss
    have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
    have hyOut := (mem_sdiff.mp (mem_filter.mp hy).1).2
    let K := insert x (insert y (J.erase a))
    have hK := swap_two hJ ha (fiber_private hx hxOut) (fiber_private hy hyOut) hne hMiss
    have hKL : K ⊆ L := insert_subset (mem_sdiff.mp (mem_filter.mp hx).1).1
      (insert_subset (mem_sdiff.mp (mem_filter.mp hy).1).1 ((erase_subset _ _).trans hJL))
    have hLost : J \ K ⊆ {a} := by
      intro v hv
      obtain ⟨hvJ, hvK⟩ := mem_sdiff.mp hv
      apply mem_singleton.mpr
      by_contra hne'
      exact hvK (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne', hvJ⟩)))
    exact hNo ⟨K, hKL, hK.1, hK.2, by simpa using card_le_card hLost⟩

theorem fiber_card_le_two {J W : Finset (Fin 67)} {a : Fin 67} (hG : G.CliqueFree 4)
    (hClique : G.IsClique (fiber G J W a : Set (Fin 67))) : (fiber G J W a).card ≤ 2 := by
  by_contra! hLarge
  obtain ⟨T, hT, hSize⟩ := exists_subset_card_eq (show 3 ≤ (fiber G J W a).card by omega)
  have hTri : G.IsNClique 3 T := ⟨hClique.subset (coe_subset.mpr hT), hSize⟩
  exact hG _ (hTri.insert (a := a) fun x hx => (fiber_contact (hT hx)).2.symm)

open Classical in
theorem induced_incidence_bound {J L : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJL : J ⊆ L)
    (hDom : ∀ x ∈ L \ J, 0 < ordinaryContacts G J x) :
    2 * (L.card - J.card) ≤ (∑ a ∈ J, ordinaryContacts G L a) +
      (oneContact G J (L \ J)).card := by
  let O := L \ J
  have hCount : (∑ a ∈ J, ordinaryContacts G L a) = ∑ x ∈ O, ordinaryContacts G J x := by
    have hAt (a : Fin 67) (ha : a ∈ J) :
        ordinaryContacts G L a = (O.bipartiteAbove G.Adj a).card := by
      change (L.filter (G.Adj a)).card = (O.bipartiteAbove G.Adj a).card
      congr 1
      ext x
      simp only [mem_filter, mem_bipartiteAbove, O, mem_sdiff]
      exact ⟨fun ⟨hxL, hax⟩ => ⟨⟨hxL, fun hxJ => hJ ha hxJ hax.ne hax⟩, hax⟩,
        fun ⟨hxO, hax⟩ => ⟨hxO.1, hax⟩⟩
    rw [sum_congr rfl hAt, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    apply sum_congr rfl
    intro x _
    change (J.bipartiteBelow G.Adj x).card = (J.filter (G.Adj x)).card
    congr 1
    ext a
    simp [G.adj_comm x a]
  have hEach (x : Fin 67) (hx : x ∈ O) :
      2 ≤ ordinaryContacts G J x + (if ordinaryContacts G J x = 1 then 1 else 0) := by
    have hPos := hDom x hx
    split <;> omega
  have hSum := sum_le_sum (s := O) hEach
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hSum
  change O.card * 2 ≤ (∑ x ∈ O, ordinaryContacts G J x) + (oneContact G J O).card at hSum
  rw [← hCount, show O.card = L.card - J.card from card_sdiff_of_subset hJL] at hSum
  simpa [Nat.mul_comm] using hSum

open Classical in
theorem Context.low_seven_enlarges (c : Context G H) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ7 : J.card = 7) :
    enlargesIn G J (lows H) := by
  by_contra hNo
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJL hNo
  have hInc := induced_incidence_bound hJ hJL hDom
  rw [c.low_size, hJ7] at hInc
  have hPriv : (oneContact G J (lows H \ J)).card ≤ 14 := by
    rw [← sum_fiber_sizes]
    have h := sum_le_sum (s := J) (fun a ha => fiber_card_le_two c.fourFree (hFib a ha))
    simpa [hJ7] using h
  have hDegrees : (∑ a ∈ J, ordinaryContacts G (lows H) a) ≤ 91 := by
    have h := sum_le_sum (s := J) (g := fun _ => (13 : Nat)) fun a _ =>
      (show ordinaryContacts G (lows H) a ≤ G.degree a by
        have hSplit := ordinary_degree_high_low_partition G H a
        change ordinaryContacts G (lows H) a + ordinaryContacts G H a = G.degree a at hSplit
        omega).trans (c.degree a)
    simpa [hJ7] using h
  omega

open Classical in
theorem Context.low_eight_fibers (c : Context G H) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ8 : J.card = 8)
    (hMax : ∀ K ⊆ lows H, G.IsIndepSet K → K.card ≤ 8) :
    (∀ a ∈ J, G.IsClique (fiber G J (lows H \ J) a : Set (Fin 67))) ∧
    4 + (∑ v ∈ H, ordinaryContacts G J v) ≤ (oneContact G J (lows H \ J)).card := by
  have hNo : ¬ enlargesIn G J (lows H) := by
    rintro ⟨K, hKL, hK, hCard, _⟩
    have h := hMax K hKL hK
    omega
  obtain ⟨hDom, hFib⟩ := induced_local_of_no_enlargement hJ hJL hNo
  have hInc := induced_incidence_bound hJ hJL hDom
  rw [c.low_size, hJ8] at hInc
  have hTotal : (∑ a ∈ J, G.degree a) ≤ 104 := by
    simpa [hJ8] using (sum_le_sum (s := J) (fun v _ => c.degree v))
  have hSplit : (∑ a ∈ J, ordinaryContacts G (lows H) a) +
      (∑ a ∈ J, ordinaryContacts G H a) = ∑ a ∈ J, G.degree a := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun v _ => ordinary_degree_high_low_partition G H v)
  have hSwap : (∑ a ∈ J, ordinaryContacts G H a) = ∑ v ∈ H, ordinaryContacts G J v := by
    calc
      _ = ∑ a ∈ J, (H.bipartiteAbove G.Adj a).card := by
        simp [ordinaryContacts, bipartiteAbove]
      _ = ∑ v ∈ H, (J.bipartiteBelow G.Adj v).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
      _ = _ := by
        apply sum_congr rfl
        intro v _
        change (J.bipartiteBelow G.Adj v).card = (J.filter (G.Adj v)).card
        congr 1
        ext a
        simp [G.adj_comm v a]
  rw [hSwap] at hSplit
  exact ⟨hFib, by omega⟩

open Classical in
theorem four_clique_absurd (hG : G.CliqueFree 4) {a b x y : Fin 67}
    (hax : G.Adj a x) (hay : G.Adj a y) (hxy : G.Adj x y)
    (hba : G.Adj b a) (hbx : G.Adj b x) (hby : G.Adj b y) : False := by
  have hTriangle : G.IsNClique 3 ({a, x, y} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨a, x, y, hax, hay, hxy, rfl⟩
  apply hG _ (hTriangle.insert (a := b) ?_)
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

open Classical in
theorem low_holder_seen {J : Finset (Fin 67)} {a v x : Fin 67}
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ8 : J.card = 8) (ha : a ∈ J)
    (hv : v ∈ fiber G J H a) (hx : x ∈ fiber G J (lows H \ J) a)
    (hMeet : ∀ K ⊆ lows H, G.IsIndepSet K → K.card = 8 → 7 ≤ (J ∩ K).card →
      0 < ordinaryContacts G K v) : G.Adj v x := by
  let K := insert x (J.erase a)
  have hxL := (mem_sdiff.mp (mem_filter.mp hx).1).1
  have hxOut := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hvOut : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 (mem_filter.mp hv).1
  have ⟨hK, hSize⟩ := swap_one hJ ha (fiber_private hx hxOut)
  have hKL : K ⊆ lows H := insert_subset hxL ((erase_subset _ _).trans hJL)
  have hSub : J.erase a ⊆ J ∩ K := fun y hy =>
    mem_inter.mpr ⟨mem_of_mem_erase hy, mem_insert_of_mem hy⟩
  have hKept : 7 ≤ (J ∩ K).card := by
    have h := card_le_card hSub
    rw [card_erase_of_mem ha, hJ8] at h
    exact h
  obtain ⟨y, hy⟩ := card_pos.mp (hMeet K hKL hK (hSize.trans hJ8) hKept)
  obtain ⟨hyK, hvy⟩ := mem_filter.mp hy
  rcases mem_insert.mp hyK with rfl | hyJ
  · exact hvy
  · exact ((fiber_private hv hvOut).2.2 y (mem_of_mem_erase hyJ) (ne_of_mem_erase hyJ) hvy).elim

end
end Erdos151.Order67.AtMostFiveHigh
