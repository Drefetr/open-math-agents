import Order67ResidualDensity

/-! Arithmetic for the three-neighbor cut in the order-twelve edge bound. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- A vertex neighborhood contains no triangle in a four-clique-free graph. -/
theorem residual_neighbor_triple_triangle_free {n : Nat}
    {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4) {v x y z : Fin n}
    (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z) :
    ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) := by
  rintro ⟨hxy, hxz, hyz⟩
  have ht : G.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  apply hG _ (ht.insert (a := v) ?_)
  intro t ht
  simp only [mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> assumption

open Classical in
/-- Every member of the eight nonneighbors of a degree-three root has at
least four neighbors inside that set. -/
theorem residual_eight_nonneighbor_internal_degree {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v x : Fin 12}
    (hS : (Gᶜ.neighborFinset v).card = 8) (hx : x ∈ Gᶜ.neighborFinset v) :
    4 ≤ (G.neighborFinset x ∩ Gᶜ.neighborFinset v).card := by
  let S := Gᶜ.neighborFinset v
  let A := G.neighborFinset x ∩ S
  let B := Gᶜ.neighborFinset x ∩ S
  have hB : B.card ≤ 3 := by
    have hcl : G.IsClique (B : Set (Fin 12)) := by
      intro a ha b hb habNe
      obtain ⟨hxa, hav⟩ := mem_inter.mp ha
      obtain ⟨hxb, hbv⟩ := mem_inter.mp hb
      by_contra hnon
      have ht : Gᶜ.IsNClique 3 ({x, a, b} : Finset (Fin 12)) :=
        is3Clique_iff.mpr ⟨x, a, b, (Gᶜ.mem_neighborFinset _ _).mp hxa,
          (Gᶜ.mem_neighborFinset _ _).mp hxb, (G.compl_adj _ _).mpr ⟨habNe, hnon⟩, rfl⟩
      apply hGc _ (ht.insert (a := v) ?_)
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact (Gᶜ.mem_neighborFinset _ _).mp hx
      · exact (Gᶜ.mem_neighborFinset _ _).mp hav
      · exact (Gᶜ.mem_neighborFinset _ _).mp hbv
    by_contra! h
    obtain ⟨T, hTB, hTcard⟩ := exists_subset_card_eq (show 4 ≤ B.card by omega)
    have hfree : G.CliqueFreeOn Set.univ 4 := hG.cliqueFreeOn
    exact hfree (Set.subset_univ _) ⟨hcl.subset hTB, hTcard⟩
  have hc : S ⊆ insert x (A ∪ B) := by
    intro y hy
    by_cases heq : y = x
    · subst y
      exact mem_insert_self _ _
    apply mem_insert_of_mem
    by_cases hadj : G.Adj x y
    · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hy⟩)
    · exact mem_union_right _ (mem_inter.mpr
        ⟨(Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨Ne.symm heq, hadj⟩), hy⟩)
  have h := (card_mono hc).trans (card_insert_le x (A ∪ B))
  have hun := card_union_le A B
  change S.card = 8 at hS
  change 4 ≤ A.card
  omega

open Classical in
/-- Two nonadjacent vertices have at most three common nonneighbors in a
graph with neither a four-clique nor an independent four-set. -/
theorem residual_common_nonadjacent_misses_le_three {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {x y : Fin n} (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) :
    ((univ.erase x |>.erase y).filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z)).card ≤ 3 := by
  let S := (univ.erase x |>.erase y).filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z)
  have hS : G.IsClique (S : Set (Fin n)) := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have hax : a ≠ x := (mem_erase.mp (mem_of_mem_erase (mem_filter.mp ha).1)).1
    have hay : a ≠ y := (mem_erase.mp (mem_filter.mp ha).1).1
    have hbx : b ≠ x := (mem_erase.mp (mem_of_mem_erase (mem_filter.mp hb).1)).1
    have hby : b ≠ y := (mem_erase.mp (mem_filter.mp hb).1).1
    by_contra hn
    have ht : Gᶜ.IsNClique 3 ({x, y, a} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨x, y, a, (G.compl_adj _ _).mpr ⟨hxy, hxy'⟩,
        (G.compl_adj _ _).mpr ⟨hax.symm, ha'.1⟩,
        (G.compl_adj _ _).mpr ⟨hay.symm, ha'.2⟩, rfl⟩
    apply hGc _ (ht.insert (a := b) ?_)
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (G.compl_adj _ _).mpr ⟨hbx, fun h => hb'.1 h.symm⟩
    · exact (G.compl_adj _ _).mpr ⟨hby, fun h => hb'.2 h.symm⟩
    · exact (G.compl_adj _ _).mpr ⟨hab.symm, fun h => hn h.symm⟩
  by_contra! h
  change 3 < S.card at h
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
  have hfree : G.CliqueFreeOn Set.univ 4 := hG.cliqueFreeOn
  exact hfree (Set.subset_univ _) ⟨hS.subset hTS, hTcard⟩

open Classical in
/-- The common misses of a nonadjacent pair have cardinality at most three,
so their cross-neighborhoods cover all but at most three elements of S. -/
theorem residual_nonadjacent_pair_crossing_general {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {x y : Fin n} (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) (S : Finset (Fin n))
    (hx : x ∉ S) (hy : y ∉ S) :
    S.card ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card + 3 := by
  let A := S.filter (G.Adj x)
  let B := S.filter (G.Adj y)
  let M := S.filter (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z)
  have hm : M.card ≤ 3 := by
    have hs : M ⊆ (univ.erase x |>.erase y).filter
        (fun z => ¬ G.Adj x z ∧ ¬ G.Adj y z) := by
      intro z hz
      obtain ⟨hzS, hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hy (h ▸ hzS),
        mem_erase.mpr ⟨fun h => hx (h ▸ hzS), mem_univ _⟩⟩, hz'⟩
    exact (card_mono hs).trans (residual_common_nonadjacent_misses_le_three hG hGc hxy hxy')
  have hcover : S ⊆ (A ∪ B) ∪ M := by
    intro z hz
    by_cases hzx : G.Adj x z
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz, hzx⟩))
    by_cases hzy : G.Adj y z
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hz, hzy⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, hzx, hzy⟩)
  have h1 := card_mono hcover
  have h2 := card_union_le (A ∪ B) M
  have h3 := card_union_le A B
  change S.card ≤ A.card + B.card + 3
  omega

open Classical in
/-- The eight-vertex instance of the nonadjacent-pair crossing bound. -/
theorem residual_nonadjacent_pair_crossing {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {x y : Fin n} (hxy : x ≠ y) (hxy' : ¬ G.Adj x y) (S : Finset (Fin n))
    (hx : x ∉ S) (hy : y ∉ S) (hS : S.card = 8) :
    5 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card := by
  have h := residual_nonadjacent_pair_crossing_general hG hGc hxy hxy' S hx hy
  omega

open Classical in
/-- An independent triple sends at least one edge to every other vertex. -/
theorem residual_independent_triple_crossing {n : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hGc : Gᶜ.CliqueFree 4)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxy' : ¬ G.Adj x y) (hxz' : ¬ G.Adj x z) (hyz' : ¬ G.Adj y z)
    (S : Finset (Fin n)) (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S) :
    S.card ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card := by
  have hcover : S ⊆ (S.filter (G.Adj x) ∪ S.filter (G.Adj y)) ∪ S.filter (G.Adj z) := by
    intro w hw
    by_cases h1 : G.Adj x w
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw, h1⟩))
    by_cases h2 : G.Adj y w
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw, h2⟩))
    by_cases h3 : G.Adj z w
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, h3⟩)
    have ht : Gᶜ.IsNClique 3 ({x, y, z} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨x, y, z, (G.compl_adj _ _).mpr ⟨hxy, hxy'⟩,
        (G.compl_adj _ _).mpr ⟨hxz, hxz'⟩,
        (G.compl_adj _ _).mpr ⟨hyz, hyz'⟩, rfl⟩
    exfalso
    apply hGc _ (ht.insert (a := w) ?_)
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (G.compl_adj _ _).mpr ⟨fun e => hx (e ▸ hw), fun h => h1 h.symm⟩
    · exact (G.compl_adj _ _).mpr ⟨fun e => hy (e ▸ hw), fun h => h2 h.symm⟩
    · exact (G.compl_adj _ _).mpr ⟨fun e => hz (e ▸ hw), fun h => h3 h.symm⟩
  have h1 := card_mono hcover
  have h2 := card_union_le (S.filter (G.Adj x) ∪ S.filter (G.Adj y)) (S.filter (G.Adj z))
  have h3 := card_union_le (S.filter (G.Adj x)) (S.filter (G.Adj y))
  omega

open Classical in
/-- Split the degree of one neighbor over the root, the other two neighbors,
and the nonneighbor set. -/
theorem residual_three_neighbor_degree_bound {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    {v x y z : Fin n} (hyz : y ≠ z) (S : Finset (Fin n))
    (hcover : ∀ w, w ∉ S → w = v ∨ w = x ∨ w = y ∨ w = z) :
    G.degree x ≤ 1 + (S.filter (G.Adj x)).card +
      (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) := by
  let A := S.filter (G.Adj x)
  let B := ({y, z} : Finset (Fin n)).filter (G.Adj x)
  have hsub : G.neighborFinset x ⊆ insert v (A ∪ B) := by
    intro w hw
    have hwx := (G.mem_neighborFinset _ _).mp hw
    by_cases hwS : w ∈ S
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hwS, hwx⟩))
    rcases hcover w hwS with rfl | rfl | rfl | rfl
    · exact mem_insert_self _ _
    · exact False.elim (G.irrefl hwx)
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨by simp, hwx⟩))
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨by simp, hwx⟩))
  have h1 := card_mono hsub
  have h2 := card_insert_le v (A ∪ B)
  have h3 := card_union_le A B
  have hB : B.card = (if G.Adj x y then 1 else 0) + (if G.Adj x z then 1 else 0) := by
    by_cases hxy : G.Adj x y <;> by_cases hxz : G.Adj x z <;>
      simp [B, filter_insert, filter_singleton, hyz, hxy, hxz]
  rw [G.card_neighborFinset_eq_degree] at h1
  change G.degree x ≤ 1 + A.card + _ + _
  omega

/-- For a degree-three root, `a`, `b`, and `c` count the cross edges from
its three neighbors to the eight nonneighbors. The three Booleans record the
edges within the root neighborhood. Each global degree is at least three;
an independent pair has at least five cross edges in total; and an independent
triple has at least eight. These bounds force seven edges away from the root. -/
theorem residual_twelve_three_neighbor_cut
    (a b c : Nat) (ab ac bc : Bool)
    (hTriangle : ¬ (ab = true ∧ ac = true ∧ bc = true))
    (ha : 2 ≤ a + (if ab then 1 else 0) + (if ac then 1 else 0))
    (hb : 2 ≤ b + (if ab then 1 else 0) + (if bc then 1 else 0))
    (hc : 2 ≤ c + (if ac then 1 else 0) + (if bc then 1 else 0))
    (hab : ab = false → 5 ≤ a + b)
    (hac : ac = false → 5 ≤ a + c)
    (hbc : bc = false → 5 ≤ b + c)
    (hEmpty : ab = false → ac = false → bc = false → 8 ≤ a + b + c) :
    7 ≤ a + b + c + (if ab then 1 else 0) +
      (if ac then 1 else 0) + (if bc then 1 else 0) := by
  cases ab <;> cases ac <;> cases bc <;> simp_all <;> omega

open Classical in
/-- Graph-to-count projection for the three neighbors. The degree inequalities
are the decomposition of their ordinary degrees into the root, the other two
neighbors, and the eight-set S. -/
theorem residual_twelve_three_graph_cut {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (htri : ¬ (G.Adj x y ∧ G.Adj x z ∧ G.Adj y z))
    (S : Finset (Fin n)) (hS : S.card = 8)
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∉ S)
    (ha : 2 ≤ (S.filter (G.Adj x)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj x z then 1 else 0))
    (hb : 2 ≤ (S.filter (G.Adj y)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj y z then 1 else 0))
    (hc : 2 ≤ (S.filter (G.Adj z)).card + (if G.Adj x z then 1 else 0) +
      (if G.Adj y z then 1 else 0)) :
    7 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
  have hcut : 7 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card + (if decide (G.Adj x y) then 1 else 0) +
      (if decide (G.Adj x z) then 1 else 0) + (if decide (G.Adj y z) then 1 else 0) := by
   apply residual_twelve_three_neighbor_cut _ _ _ (decide (G.Adj x y))
    (decide (G.Adj x z)) (decide (G.Adj y z))
   · simpa using htri
   · simpa using ha
   · simpa using hb
   · simpa using hc
   · intro h
     exact residual_nonadjacent_pair_crossing hG hGc hxy (by simpa using h) S hx hy hS
   · intro h
     exact residual_nonadjacent_pair_crossing hG hGc hxz (by simpa using h) S hx hz hS
   · intro h
     exact residual_nonadjacent_pair_crossing hG hGc hyz (by simpa using h) S hy hz hS
   · intro h1 h2 h3
     have h := residual_independent_triple_crossing hGc hxy hxz hyz
       (by simpa using h1) (by simpa using h2) (by simpa using h3) S hx hy hz
     omega
  simpa using hcut

open Classical in
/-- The seven-edge cut for an actual degree-three root, with its three
neighbors named. -/
theorem residual_twelve_degree_three_root_cut {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v x y z : Fin 12}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : G.neighborFinset v = {x, y, z})
    (hminx : 3 ≤ G.degree x) (hminy : 3 ≤ G.degree y) (hminz : 3 ≤ G.degree z) :
    let S := Gᶜ.neighborFinset v
    7 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) := by
  let S := Gᶜ.neighborFinset v
  have hadj : G.Adj v x ∧ G.Adj v y ∧ G.Adj v z := by
    have h : x ∈ G.neighborFinset v ∧ y ∈ G.neighborFinset v ∧ z ∈ G.neighborFinset v := by
      rw [hN]
      simp
    simpa using h
  have hvdeg : G.degree v = 3 := by
    rw [← G.card_neighborFinset_eq_degree, hN]
    simp [hxy, hxz, hyz]
  have hS : S.card = 8 := by simp [S, G.degree_compl, hvdeg]
  have hout {w} (hw : G.Adj v w) : w ∉ S := by
    intro h
    exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp h)).2 hw
  have hcover : ∀ w, w ∉ S → w = v ∨ w = x ∨ w = y ∨ w = z := by
    intro w hw
    by_cases h : w = v
    · exact Or.inl h
    have had : G.Adj v w := by
      by_contra hn
      apply hw
      exact (Gᶜ.mem_neighborFinset _ _).mpr ((G.compl_adj _ _).mpr ⟨Ne.symm h, hn⟩)
    have hm := (G.mem_neighborFinset _ _).mpr had
    rw [hN] at hm
    simp only [mem_insert, mem_singleton] at hm
    exact Or.inr hm
  have ha := residual_three_neighbor_degree_bound (G := G) hyz S hcover
  have hb := residual_three_neighbor_degree_bound (G := G) (v := v) (x := y) hxz S (by
    intro w hw
    have h := hcover w hw
    tauto)
  have hc := residual_three_neighbor_degree_bound (G := G) (v := v) (x := z) hxy S (by
    intro w hw
    have h := hcover w hw
    tauto)
  apply residual_twelve_three_graph_cut hG hGc hxy hxz hyz
    (residual_neighbor_triple_triangle_free hG hadj.1 hadj.2.1 hadj.2.2)
    S hS (hout hadj.1) (hout hadj.2.1) (hout hadj.2.2)
  · omega
  · simp only [G.adj_comm y x] at hb
    omega
  · simp only [G.adj_comm z x, G.adj_comm z y] at hc
    omega

private theorem residual_cross_degree_sum {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborFinset x ∩ T).card) =
      ∑ x ∈ T, (G.neighborFinset x ∩ S).card := by
  have hcard (v : Fin n) (U : Finset (Fin n)) :
      (G.neighborFinset v ∩ U).card = ∑ u ∈ U, if G.Adj v u then (1 : ℕ) else 0 := by
    have hset : G.neighborFinset v ∩ U = U.filter (G.Adj v) := by
      ext u
      simp [and_comm]
    rw [hset, card_eq_sum_ones, sum_filter]
  simp_rw [hcard]
  rw [sum_comm]
  exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => by simp only [G.adj_comm y x]))

open Classical in
/-- Handshaking for the cut around a degree-three vertex. -/
theorem residual_twelve_degree_three_edges {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v x y z : Fin 12}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hN : G.neighborFinset v = {x, y, z})
    (hminx : 3 ≤ G.degree x) (hminy : 3 ≤ G.degree y) (hminz : 3 ≤ G.degree z) :
    26 ≤ G.edgeFinset.card := by
  let S := Gᶜ.neighborFinset v
  have hadj : G.Adj v x ∧ G.Adj v y ∧ G.Adj v z := by
    have h : x ∈ G.neighborFinset v ∧ y ∈ G.neighborFinset v ∧ z ∈ G.neighborFinset v := by
      rw [hN]
      simp
    simpa using h
  have hvx := hadj.1.ne
  have hvy := hadj.2.1.ne
  have hvz := hadj.2.2.ne
  have hvdeg : G.degree v = 3 := by
    rw [← G.card_neighborFinset_eq_degree, hN]
    simp [hxy, hxz, hyz]
  have hS : S.card = 8 := by simp [S, G.degree_compl, hvdeg]
  have hT : Sᶜ = ({v, x, y, z} : Finset (Fin 12)) := by
    ext w
    by_cases hw : w = v
    · subst w
      simp [S]
    · have hmem : w ∈ Sᶜ ↔ G.Adj v w := by
        simp only [mem_compl, S, Gᶜ.mem_neighborFinset, G.compl_adj]
        simp [Ne.symm hw]
      rw [hmem, ← G.mem_neighborFinset, hN]
      simp [hw]
  let dS (w : Fin 12) := (G.neighborFinset w ∩ S).card
  let dT (w : Fin 12) := (G.neighborFinset w ∩ Sᶜ).card
  have hpart (w) : dS w + dT w = G.degree w := by
    have h := card_inter_add_card_sdiff (G.neighborFinset w) S
    have heq : G.neighborFinset w \ S = G.neighborFinset w ∩ Sᶜ := by ext; simp
    simpa only [dS, dT, heq, G.card_neighborFinset_eq_degree] using h
  have hInternal : 32 ≤ ∑ w ∈ S, dS w := by
    have hcount : (∑ _ ∈ S, (4 : ℕ)) ≤ ∑ w ∈ S, dS w :=
      sum_le_sum (fun w hw => residual_eight_nonneighbor_internal_degree hG hGc hS hw)
    rw [sum_const, hS] at hcount
    simpa using hcount
  have hCross := residual_cross_degree_sum (G := G) S Sᶜ
  change (∑ w ∈ S, dT w) = ∑ w ∈ Sᶜ, dS w at hCross
  have hCut := residual_twelve_degree_three_root_cut hG hGc hxy hxz hyz hN hminx hminy hminz
  have hCutSum : 14 ≤ 2 * (∑ w ∈ Sᶜ, dS w) + (∑ w ∈ Sᶜ, dT w) - 6 := by
    have hds (w) : dS w = (S.filter (G.Adj w)).card := by
      apply congrArg Finset.card
      ext t
      simp [and_comm]
    have hdt (w) : dT w = (({v, x, y, z} : Finset (Fin 12)).filter (G.Adj w)).card := by
      apply congrArg Finset.card
      ext t
      simp [hT, and_comm]
    have hdsv : dS v = 0 := by
      rw [hds]
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro w hw hwadj
      exact ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hw)).2 hwadj
    rw [hT]
    simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, hvx, hvy, hvz,
      hxy, hxz, hyz, or_self, not_false_eq_true]
    simp only [hdsv, hds, hdt] at *
    change 7 ≤ (S.filter (G.Adj x)).card + (S.filter (G.Adj y)).card +
      (S.filter (G.Adj z)).card + (if G.Adj x y then 1 else 0) +
      (if G.Adj x z then 1 else 0) + (if G.Adj y z then 1 else 0) at hCut
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj x z <;> by_cases h3 : G.Adj y z <;>
      simp only [h1, h2, h3, if_true, if_false] at hCut <;>
      simp [filter_insert, filter_singleton, G.adj_comm, hadj.1, hadj.2.1, hadj.2.2,
        hvx, hvy, hvz, hxy, hxz, hyz, h1, h2, h3] <;> omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl S (fun w => G.degree w)] at hsum
  simp_rw [← hpart, sum_add_distrib] at hsum
  rw [hCross] at hsum
  omega

open Classical in
/-- The Ramsey-nine bound gives minimum degree three at order twelve. -/
theorem residual_twelve_min_degree {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin 12) : 3 ≤ G.degree v := by
  have h : (Gᶜ.neighborFinset v).card ≤ 8 := by
    apply card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine (by simpa using hG)
    intro T hT hclique
    apply hGc _ (hclique.insert (a := v) ?_)
    intro w hw
    exact (Gᶜ.mem_neighborFinset _ _).mp (hT hw)
  rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin] at h
  omega

open Classical in
/-- A degree-three vertex alone forces the order-twelve edge floor 26. -/
theorem residual_twelve_edges_of_degree_three {G : SimpleGraph (Fin 12)}
    [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v : Fin 12}
    (hv : G.degree v = 3) : 26 ≤ G.edgeFinset.card := by
  have hcard : (G.neighborFinset v).card = 3 := by simpa using hv
  obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := card_eq_three.mp hcard
  exact residual_twelve_degree_three_edges hG hGc hxy hxz hyz hN
    (residual_twelve_min_degree hG hGc x) (residual_twelve_min_degree hG hGc y)
    (residual_twelve_min_degree hG hGc z)

end Erdos151.Order67
