import Order67ElevenAnchorSixNineSingleCosts

/-! The six-vertex, nine-edge residues with one forced triangle. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

namespace ElevenNineSingle

noncomputable section

variable {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {k : Fin 2}

private theorem Context.forced (c : Context G I k) {x y : Fin 3} (hne : x ≠ y) :
    ElevenAnchorForcedEdge G (R G I) (c.v (triangle k x)) (c.v (triangle k y)) :=
  eleven_nine_physical_forced c.e c.adj (triangle_forced k x y hne)

private theorem Context.triangle_degrees (c : Context G I k) (j : Fin 3) :
    2 ≤ ordinaryCount G I (c.v (triangle k j)) := by
  have h01 := c.forced (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := c.forced (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := c.forced (show (1 : Fin 3) ≠ 2 by decide)
  have step {x y z : Fin 6}
      (hXY : ElevenAnchorForcedEdge G (R G I) (c.v x) (c.v y))
      (hXZ : ElevenAnchorForcedEdge G (R G I) (c.v x) (c.v z))
      (hYZ : G.Adj (c.v y) (c.v z)) :
      2 ≤ ordinaryCount G I (c.v x) :=
    eleven_forced_triangle_two_anchors c.fourFree c.no14 c.indep c.size
      (c.mem x) (c.mem y) (c.mem z) hXY hXZ hYZ
  fin_cases j
  · exact step h01 h02 h12.1
  · exact step (eleven_forced_edge_symm h01) h12 h02.1
  · exact step (eleven_forced_edge_symm h02) (eleven_forced_edge_symm h12) h01.1

open Classical in
private theorem Context.no_zero_of_profile (c : Context G I k) (h0 : groupCount G I 0 = 0) :
    ∀ a ∈ I, privateSize G I a ≠ 0 := by
  have hCount := c.group_card 0
  change (group G I 0).card = groupCount G I 0 at hCount
  rw [h0, card_eq_zero] at hCount
  intro a ha hp
  have hMem := (mem_group (G := G) (I := I)).mpr ⟨ha, hp⟩
  simp [hCount] at hMem

open Classical in
private theorem ordinary_sum :
    ordinaryTotal G I + uniqueTotal G I =
      ∑ x ∈ R G I, (ordinaryCount G I x + if ordinaryCount G I x = 1 then 1 else 0) := by
  classical
  change (∑ x ∈ R G I, ordinaryCount G I x) +
    (∑ a ∈ I, (ordinaryUnique (G := G) I (R G I) a).card) = _
  rw [ordinaryUnique_card_sum, sum_add_distrib, ← sum_filter]
  simp [ordinaryCount]

open Classical in
private theorem Context.one_ordinary_excess (c : Context G I k)
    (hOrd : ordinaryTotal G I + uniqueTotal G I ≤ 13) {x y : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hne : x ≠ y)
    (hX : 3 ≤ ordinaryCount G I x) (hY : 3 ≤ ordinaryCount G I y) : False := by
  let D := fun z => ordinaryCount G I z + if ordinaryCount G I z = 1 then 1 else 0
  have hLow (z : Fin 67) (hz : z ∈ R G I) : 2 ≤ D z := by
    obtain ⟨a, ha, hadj⟩ := c.localI.1 z (mem_residue.mp hz).1
    have hPos : 0 < ordinaryCount G I z := card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hadj⟩⟩
    dsimp only [D]
    split <;> omega
  have hSum : ∑ z ∈ R G I, D z ≤ 13 := ordinary_sum ▸ hOrd
  exact eleven_six_ordinary_one_excess c.residueSize hLow hSum hx hy hne
    (hX.trans (Nat.le_add_right _ _)) (hY.trans (Nat.le_add_right _ _))

open Classical in
private theorem Context.three_one_private (c : Context G I k)
    (hNoZero : ∀ a ∈ I, privateSize G I a ≠ 0)
    (hOrd : ordinaryTotal G I + uniqueTotal G I ≤ 13) : 3 ≤ groupCount G I 1 := by
  let x := c.v (triangle k 0)
  let y := c.v (triangle k 1)
  let z := c.v (triangle k 2)
  have hx : x ∈ R G I := c.mem _
  have hy : y ∈ R G I := c.mem _
  have hz : z ∈ R G I := c.mem _
  have hxy : ElevenAnchorForcedEdge G (R G I) x y := c.forced (x := 0) (y := 1) (by decide)
  have hxz : ElevenAnchorForcedEdge G (R G I) x z := c.forced (x := 0) (y := 2) (by decide)
  have hyz : ElevenAnchorForcedEdge G (R G I) y z := c.forced (x := 1) (y := 2) (by decide)
  have hOne {u v w : Fin 67} (hu : u ∈ R G I) (hv : v ∈ R G I) (hw : w ∈ R G I)
      (hUV : ElevenAnchorForcedEdge G (R G I) u v)
      (hUW : ElevenAnchorForcedEdge G (R G I) u w)
      (hVW : ElevenAnchorForcedEdge G (R G I) v w) :
      ∃ a ∈ group G I 1, G.Adj a u ∧ G.Adj a v :=
    by
      obtain ⟨a, ha, hau, hav⟩ := eleven_anchor_forced_edge_common c.no14 c.indep c.size hu hv hUV
      have hp := eleven_anchor_private_size_le_three c.no14 c.indep c.size ha
      have hNotTwo (hp2 : privateSize G I a = 2) : False := by
        obtain ⟨hU, hV⟩ := eleven_two_private_forced_triangle_degree c.fourFree c.no14
          c.indep c.size ha hp2 hu hv hw hUV.1 hUW hVW hau hav
        exact c.one_ordinary_excess hOrd hu hv hUV.1.ne hU hV
      have hNotThree (hp3 : privateSize G I a = 3) : False := by
        have hZero := (eleven_anchor_link_caps c.fourFree c.no14 c.indep c.size ha).2.2.2 hp3
        have hPos : 0 < (tenAnchorLink (G := G) I a).card :=
          card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hau⟩⟩
        exact (Nat.ne_of_gt hPos) hZero
      have hp0 := hNoZero a ha
      change privateSize G I a ≤ 3 at hp
      have hp1 : privateSize G I a = 1 := by
        by_cases h2 : privateSize G I a = 2
        · exact (hNotTwo h2).elim
        by_cases h3 : privateSize G I a = 3
        · exact (hNotThree h3).elim
        omega
      exact ⟨a, mem_group.mpr ⟨ha, hp1⟩, hau, hav⟩
  obtain ⟨a, ha, hax, hay⟩ := hOne hx hy hz hxy hxz hyz
  obtain ⟨b, hb, hbx, hbz⟩ := hOne hx hz hy hxz hxy (eleven_forced_edge_symm hyz)
  obtain ⟨d, hd, hdy, hdz⟩ := hOne hy hz hx hyz (eleven_forced_edge_symm hxy)
    (eleven_forced_edge_symm hxz)
  have forbids {a : Fin 67} (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z) : False := by
    have ht : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨x, y, z, hxy.1, hxz.1, hyz.1, rfl⟩
    apply c.fourFree _ (ht.insert (a := a) ?_)
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hab : a ≠ b := fun e => forbids hax hay (e.symm ▸ hbz)
  have had : a ≠ d := fun e => forbids hax hay (e.symm ▸ hdz)
  have hbd : b ≠ d := fun e => forbids hbx (e.symm ▸ hdy) hbz
  have hSub : ({a, b, d} : Finset (Fin 67)) ⊆ group G I 1 :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have hl := card_le_card hSub
  have hc := c.group_card 1
  change (group G I 1).card = groupCount G I 1 at hc
  simpa [hab, had, hbd, hc] using hl

open Classical in
private theorem Context.profile51_impossible (c : Context G I k)
    (h0 : groupCount G I 0 = 1)
    (hBase : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 51) : False := by
  have hB := c.ledger
  have hQ₀ := c.unique_zero_bound
  have hBadC := c.deficient_card
  obtain ⟨hOrd, hBudget⟩ := c.physical_budget
  have hQ₂ : uniqueZero G I = 2 := by omega
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (deficient G I).card by omega)
  obtain ⟨hk, hUB, _, _⟩ := c.deficiency_shape hb
  subst k
  have hC := c.group_card 0
  change (group G I 0).card = groupCount G I 0 at hC
  obtain ⟨a, ha⟩ := card_eq_one.mp (hC.trans h0)
  have haG : a ∈ group G I 0 := by rw [ha]; simp
  have haI := (mem_group.mp haG).1
  have hap := (mem_group.mp haG).2
  have hbp := (mem_filter.mp hb).2.1
  have hab : a ≠ b := by
    rintro rfl
    omega
  have hQa : (uniques G I a).card = 2 := by
    change (∑ j ∈ group G I 0, (uniques G I j).card) = 2 at hQ₂
    simpa [ha] using hQ₂
  have hN₅ := (mem_filter.mp (show c.v 5 ∈ uniques G I b by simp [hUB])).2
  have hOnly (x : Fin 6) (hx : c.v x ∈ uniques G I a) : x = 1 ∨ x = 2 := by
    have hN := (mem_filter.mp hx).2
    have hNT (j : Fin 3) : x ≠ triangle 1 j := by
      intro he
      subst x
      have hDeg := c.triangle_degrees j
      change 2 ≤ (ordinaryNeighbors (G := G) I (c.v (triangle 1 j))).card at hDeg
      rw [hN, card_singleton] at hDeg
      omega
    rcases outside_triangle_33 x hNT with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst x
      exact (hab (singleton_inj.mp (hN.symm.trans hN₅))).elim
  obtain ⟨u, hu, v, hv, hne⟩ := one_lt_card.mp (show 1 < (uniques G I a).card by omega)
  obtain ⟨x, rfl⟩ := c.labelOf (mem_filter.mp hu).1
  obtain ⟨y, rfl⟩ := c.labelOf (mem_filter.mp hv).1
  have hxy := (c.adj x y).mp (two_uniques_adjacent c.localI haI hu hv hne)
  rcases hOnly x hu with rfl | rfl <;> rcases hOnly y hv with rfl | rfl
  · exact hne rfl
  · exact (by decide +kernel : ¬ (elevenNineGraph 33).Adj 1 2) hxy
  · exact (by decide +kernel : ¬ (elevenNineGraph 33).Adj 2 1) hxy
  · exact hne rfl

open Classical in
theorem Context.profile (c : Context G I k)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) :
    groupCount G I 0 = 0 ∧ groupCount G I 1 = 3 ∧ groupCount G I 2 = 0 ∧ groupCount G I 3 = 8 := by
  have hCat := eleven_anchor_actual_profile_mem_catalogue c.fourFree c.no14 c.indep c.localI c.size hCut
  dsimp only at hCat
  rw [c.residueSize, c.edgeCount] at hCat
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 6, 9,
    groupCount G I 0, groupCount G I 1, groupCount G I 2, groupCount G I 3] ∈
    elevenAnchorProfiles73 at hCat
  simp [elevenAnchorProfiles73] at hCat
  have hn51 : ¬ (groupCount G I 0 = 1 ∧ 3 * groupCount G I 2 + 6 * groupCount G I 3 = 51) :=
    fun h => c.profile51_impossible h.1 h.2
  have h0 : groupCount G I 0 = 0 := by
    rcases hCat with h | h | h | h | h <;> omega
  have h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48 := by
    rcases hCat with h | h | h | h | h <;> omega
  have hQ₀ := c.unique_zero_bound
  have hB := c.ledger
  have hBad := c.deficient_card
  have hBudget := c.physical_budget.2
  have hc1 := c.three_one_private (c.no_zero_of_profile h0) (by omega)
  rcases hCat with h | h | h | h | h <;> omega

open Classical in
private def support (c : Context G I k) (a : Fin 3 ↪ Fin 67) (x : Fin 6) : Finset (Fin 3) :=
  univ.filter (fun j => G.Adj (a j) (c.v x))

private theorem mem_support {c : Context G I k} {a : Fin 3 ↪ Fin 67} {x : Fin 6} {j : Fin 3} :
    j ∈ support c a x ↔ G.Adj (a j) (c.v x) := by
  classical
  simp [support]

private def AnchorRange (a : Fin 3 ↪ Fin 67) (I : Finset (Fin 67)) (G : SimpleGraph (Fin 67)) : Prop :=
  ∀ b ∈ I, ∀ v ∈ R G I, G.Adj b v → ∃ j, b = a j

open Classical in
private theorem support_map (c : Context G I k) (a : Fin 3 ↪ Fin 67)
    (ha : ∀ j, a j ∈ I) (hAll : AnchorRange a I G) (x : Fin 6) :
    (support c a x).map a = ordinaryNeighbors (G := G) I (c.v x) := by
  ext b
  constructor
  · intro hb
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    exact mem_ordinaryNeighbors.mpr ⟨ha j, (mem_support.mp hj).symm⟩
  · intro hb
    obtain ⟨hbI, hxb⟩ := mem_ordinaryNeighbors.mp hb
    obtain ⟨j, rfl⟩ := hAll b hbI _ (c.mem x) hxb.symm
    exact mem_map.mpr ⟨j, mem_support.mpr hxb.symm, rfl⟩

open Classical in
private theorem support_card (c : Context G I k) (a : Fin 3 ↪ Fin 67)
    (ha : ∀ j, a j ∈ I) (hAll : AnchorRange a I G) (x : Fin 6) :
    (support c a x).card = ordinaryCount G I (c.v x) := by
  change (support c a x).card = (ordinaryNeighbors (G := G) I (c.v x)).card
  rw [← support_map c a ha hAll x, card_map]

open Classical in
private theorem Context.no_deficiency_cap (c : Context G I k)
    (h0 : groupCount G I 0 = 0) (h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    (hDef : deficient G I = ∅) {x : Fin 67} (hx : x ∈ R G I) : ordinaryCount G I x ≤ 2 := by
  have hQ₀ := c.unique_zero_bound
  have hOrd := c.physical_budget.1
  have hBudget := c.physical_budget.2
  have hB := c.ledger
  rw [hDef, card_empty] at hB
  have hExact : ordinaryTotal G I + uniqueTotal G I = 2 * (R G I).card := by
    rw [c.residueSize]
    omega
  exact ten_anchor_exact_ordinary_contacts_le_two c.localI hExact x hx

open Classical in
private theorem Context.bare_free_singleton_peer (c : Context G I k)
    (a : Fin 3 ↪ Fin 67) (ha : ∀ j, a j ∈ I ∧ privateSize G I (a j) = 1)
    (hAll : AnchorRange a I G)
    (h0 : groupCount G I 0 = 0) (h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    (hDef : deficient G I = ∅) {x : Fin 6} (hx : (support c a x).card = 1)
    (hClean : BareFree G I (c.v x)) : coUnique (support c a) x := by
  obtain ⟨j, hj⟩ := card_eq_one.mp hx
  have hX : c.v x ∈ uniques G I (a j) := by
    refine mem_filter.mpr ⟨c.mem x, ?_⟩
    rw [← support_map c a (fun j => (ha j).1) hAll x, hj, map_singleton]
  obtain ⟨y, hy, hyNe⟩ := c.clean_unique_has_peer (ha j).1 (ha j).2 hX hClean
    (c.no_zero_of_profile h0) h48 hDef
  obtain ⟨v, rfl⟩ := c.labelOf (mem_filter.mp hy).1
  have hY : (support c a v).map a = {a j} :=
    (support_map c a (fun j => (ha j).1) hAll v).trans (mem_filter.mp hy).2
  exact ⟨v, fun he => hyNe (congrArg c.v he),
    map_injective a (by simpa [hj] using hY)⟩

private theorem Context.supports_bare_disjoint (c : Context G I k) (a : Fin 3 ↪ Fin 67)
    {x y : Fin 6} (hb : Bare G (c.v x) (c.v y)) :
    Disjoint (support c a x) (support c a y) :=
  Finset.disjoint_left.mpr fun j hjx hjy => hb.2 ⟨a j, mem_support.mp hjx, mem_support.mp hjy⟩

open Classical in
private theorem Context.supports33 (c : Context G I 1)
    (a : Fin 3 ↪ Fin 67) (ha : ∀ j, a j ∈ I ∧ privateSize G I (a j) = 1)
    (hAll : AnchorRange a I G)
    (h0 : groupCount G I 0 = 0) (h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    {x : Fin 6} (hLeaf : x = 1 ∨ x = 2) :
    (support c a x).card ≤ 2 ∧ ((support c a x).card = 1 →
      Disjoint (support c a x) (support c a 5) ∨ coUnique (support c a) x) := by
  have hEdge {b : Fin 67} (hb : b ∈ deficient G I) : Bare G (c.v 5) (c.v x) := by
    rcases hLeaf with rfl | rfl
    · exact (c.deficiency_shape hb).2.2.1
    · exact (c.deficiency_shape hb).2.2.2
  have hPossible (y : Fin 6) (hy : possibleBare 1 x y) : y = 5 := by
    rcases hLeaf with rfl | rfl
    · exact bare_candidate_neighbors.2.2.2.2.1 y hy
    · exact bare_candidate_neighbors.2.2.2.2.2 y hy
  constructor
  · by_cases hDef : deficient G I = ∅
    · rw [support_card c a (fun j => (ha j).1) hAll]
      exact c.no_deficiency_cap h0 h48 hDef (c.mem x)
    · obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.mpr hDef
      have hUB := (c.deficiency_shape hb).2.1
      have hU : c.v 5 ∈ uniques G I b := by simp [hUB]
      obtain ⟨j, hj⟩ := hAll b (mem_filter.mp hb).1 _ (c.mem 5) (unique_anchor_contact hU).symm
      have hMiss : j ∉ support c a x := fun hx =>
        (hEdge hb).2 ⟨b, (unique_anchor_contact hU).symm, hj.symm ▸ mem_support.mp hx⟩
      have hSub : support c a x ⊆ (univ : Finset (Fin 3)).erase j :=
        fun l hl => mem_erase.mpr ⟨fun he => hMiss (he ▸ hl), mem_univ _⟩
      simpa using card_le_card hSub
  · intro hx
    by_cases hBare : Bare G (c.v 5) (c.v x)
    · exact Or.inl (c.supports_bare_disjoint a hBare).symm
    · have hDef : deficient G I = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hb => hBare (hEdge hb)
      have hClean : BareFree G I (c.v x) := by
        intro y hy hb
        obtain ⟨j, rfl⟩ := c.labelOf hy
        have hJ := hPossible j (c.possible hb)
        subst j
        exact hBare ⟨hb.1.symm, fun ⟨w, hw5, hwx⟩ => hb.2 ⟨w, hwx, hw5⟩⟩
      exact Or.inr (c.bare_free_singleton_peer a ha hAll h0 h48 hDef hx hClean)

open Classical in
private theorem Context.triple_absurd (c : Context G I k)
    (a : Fin 3 ↪ Fin 67) (ha : ∀ j, a j ∈ I ∧ privateSize G I (a j) = 1)
    (hAll : AnchorRange a I G) (hTriple : linkedTriple k (support c a)) : False := by
  obtain ⟨i, ⟨T, hT⟩, hLink, hTri, hSafe⟩ := hTriple
  have hTCard : T.card = 3 := (mem_powersetCard.mp hT).2
  let emb := c.e.toEmbedding.trans (Function.Embedding.subtype _)
  let J := T.map emb
  let P := privateGroup (G := G) I (a i)
  have hMap (v : Fin 67) (hv : v ∈ J) : ∃ j ∈ T, c.v j = v := mem_map.mp hv
  have hJ : J ⊆ R G I := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := hMap v hv
    exact c.mem j
  have hAdj (x : Fin 67) (hx : x ∈ J) : G.Adj (a i) x := by
    obtain ⟨j, hj, rfl⟩ := hMap x hx
    exact mem_support.mp (hLink j hj)
  have hJSafe : Safe G J := by
    constructor
    · intro x hx y hy z hz hh
      obtain ⟨u, hu, rfl⟩ := hMap x hx
      obtain ⟨v, hv, rfl⟩ := hMap y hy
      obtain ⟨w, hw, rfl⟩ := hMap z hz
      exact hTri u hu v hv w hw ⟨(c.adj u v).mp hh.1, (c.adj u w).mp hh.2.1,
        (c.adj v w).mp hh.2.2⟩
    · intro x hx y hy hb
      exact hb.2 ⟨a i, hAdj x hx, hAdj y hy⟩
  have hMiss (x : Fin 67) (hx : x ∈ J) (p : Fin 67) (hp : p ∈ P) : ¬ G.Adj x p :=
    fun hxp => (privateGroup_bare hp).2 ⟨x, (hAdj x hx).symm, hxp⟩
  have hBlocked (b : Fin 67) (hb : b ∈ I.erase (a i)) (x : Fin 67) (hx : x ∈ J)
      (y : Fin 67) (hy : y ∈ J) (hxy : G.Adj x y) : ¬ (G.Adj b x ∧ G.Adj b y) := by
    rintro ⟨hbx, hby⟩
    obtain ⟨u, hu, rfl⟩ := hMap x hx
    obtain ⟨v, hv, rfl⟩ := hMap y hy
    obtain ⟨j, rfl⟩ := hAll b (mem_of_mem_erase hb) _ (c.mem u) hbx
    have hm := hSafe u hu v hv ((c.adj u v).mp hxy)
      (mem_inter.mpr ⟨mem_support.mpr hbx, mem_support.mpr hby⟩)
    exact (ne_of_mem_erase hb) (congrArg a (mem_singleton.mp hm))
  have hBudget := eleven_anchor_safe_replacement_budget c.no14 c.indep c.size (ha i).1
    hJ (show P ⊆ privateGroup (G := G) I (a i) from Subset.rfl) hJSafe hMiss hBlocked
  have hJCard : J.card = 3 := by rw [show J = T.map emb by rfl, card_map, hTCard]
  have hPCard : P.card = 1 := (ha i).2
  omega

open Classical in
private theorem Context.normalized_supports_absurd (c : Context G I k)
    (a : Fin 3 ↪ Fin 67) (ha : ∀ j, a j ∈ I ∧ privateSize G I (a j) = 1)
    (hAll : AnchorRange a I G)
    (h0 : groupCount G I 0 = 0) (h48 : 3 * groupCount G I 2 + 6 * groupCount G I 3 = 48)
    (hNorm : ∀ x j, G.Adj (a j) (c.v (triangle k x)) ↔ x ≠ j) : False := by
  let N := support c a
  have hNonempty (x : Fin 6) : (N x).Nonempty := by
    obtain ⟨b, hb, hxb⟩ := c.localI.1 (c.v x) (mem_residue.mp (c.mem x)).1
    obtain ⟨j, rfl⟩ := hAll b hb _ (c.mem x) hxb.symm
    exact ⟨j, mem_support.mpr hxb.symm⟩
  have hS0 : N (triangle k 0) = {1, 2} := by
    ext j
    change j ∈ support c a (triangle k 0) ↔ _
    rw [mem_support, hNorm]
    fin_cases j <;> decide
  have hS1 : N (triangle k 1) = {0, 2} := by
    ext j
    change j ∈ support c a (triangle k 1) ↔ _
    rw [mem_support, hNorm]
    fin_cases j <;> decide
  have hS2 : N (triangle k 2) = {0, 1} := by
    ext j
    change j ∈ support c a (triangle k 2) ↔ _
    rw [mem_support, hNorm]
    fin_cases j <;> decide
  apply c.triple_absurd a ha hAll
  change linkedTriple k N
  fin_cases k
  · have hDef : deficient G I = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hb => (by decide : (0 : Fin 2) ≠ 1) (c.deficiency_shape hb).1
    have hCap (x : Fin 6) : (N x).card ≤ 2 := by
      change (support c a x).card ≤ 2
      rw [support_card c a (fun j => (ha j).1) hAll]
      exact c.no_deficiency_cap h0 h48 hDef (c.mem x)
    have hPeer : (N 0).card = 1 → coUnique N 0 :=
      fun h => c.bare_free_singleton_peer a ha hAll h0 h48 hDef h
        (c.clean 0 bare_candidate_neighbors.2.2.2.1)
    have he : N = support18 (N 0) (N 2) (N 5) := by
      funext x
      fin_cases x
      · rfl
      · exact hS0
      · rfl
      · exact hS1
      · exact hS2
      · rfl
    have hs := supports18_linked_triple (N 0) (N 2) (N 5)
    rw [← he] at hs
    exact hs (fun x => ⟨hNonempty x, hCap x⟩) hPeer
  · have h1 := c.supports33 a ha hAll h0 h48 (Or.inl (rfl : (1 : Fin 6) = 1))
    have h2 := c.supports33 a ha hAll h0 h48 (Or.inr (rfl : (2 : Fin 6) = 2))
    have he : N = support33 (N 1) (N 2) (N 5) := by
      funext x
      fin_cases x
      · exact hS0
      · rfl
      · rfl
      · exact hS1
      · exact hS2
      · rfl
    have hs := supports33_linked_triple (N 1) (N 2) (N 5)
    rw [← he] at hs
    exact hs hNonempty h1.1 h2.1 h1.2 h2.2

open Classical in
theorem Context.excluded (c : Context G I k)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) : False := by
  have hProf := c.profile hCut
  obtain ⟨a, ha, hAll⟩ := eleven_anchor_three_one_private_labels
    c.fourFree c.no14 c.indep c.size hProf
  obtain ⟨colors, hInj, hRel⟩ := eleven_nine_forced_triangle_colors c.fourFree c.no14 c.indep c.size
    c.e c.adj a hAll (triangle k) (triangle_forced k)
  let p := Equiv.ofBijective colors ⟨hInj, Finite.surjective_of_injective hInj⟩
  let b : Fin 3 ↪ Fin 67 := p.toEmbedding.trans a
  have hb (j : Fin 3) : b j ∈ I ∧ privateSize G I (b j) = 1 := ha (colors j)
  have hRange : AnchorRange b I G := by
    intro j hj v hv hadj
    obtain ⟨i, he⟩ := hAll j hj v hv hadj
    refine ⟨p.symm i, ?_⟩
    change j = a (p (p.symm i))
    rwa [p.apply_symm_apply]
  have hColors (x j : Fin 3) : G.Adj (b j) (c.v (triangle k x)) ↔ x ≠ j :=
    (hRel x (colors j)).trans (not_congr ⟨fun he => hInj he, congrArg colors⟩)
  obtain ⟨h0, _, h2, h3⟩ := hProf
  exact c.normalized_supports_absurd b hb hRange h0 (by omega) hColors

end
end ElevenNineSingle

open Classical in
/-- The two nine-edge, six-vertex shapes with a single forced triangle
contradict the effective-contact budget. -/
theorem eleven_nine_single_triangle_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (residue (G := G) I).card = 6)
    (hE : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9)
    (k : Fin 2) (e : Fin 6 ≃ (residue (G := G) I : Set (Fin 67)))
    (hAdj : ∀ x y, G.Adj (e x).val (e y).val ↔ (elevenNineGraph (ElevenNineSingle.label k)).Adj x y) :
    False :=
  ElevenNineSingle.Context.excluded ⟨hG, hNo14, hI, hLocal, hSize, hR, hE, e, hAdj⟩ hCut

#print axioms eleven_nine_single_triangle_excluded

end Erdos151.Order67
