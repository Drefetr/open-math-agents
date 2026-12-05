import Order67ElevenAnchorSixSix
import Order67ElevenAnchorResidualAtlasCases
import Order67ElevenAnchorReplayDegree

/-! Forced edges in the five-vertex, six-edge eleven-anchor residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

namespace FiveSix

noncomputable section

variable {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}

private abbrev R (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) := residue (G := G) I
private abbrev p (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) :=
  (privateGroup (G := G) I a).card

private structure Context (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) where
  fourFree : G.CliqueFree 4
  no14 : ∀ S, Safe G S → S.card ≤ 13
  indep : G.IsIndepSet I
  localI : OrdinaryLocal G I
  size : I.card = 11
  positive : ∀ a ∈ I, 1 ≤ p G I a

private noncomputable def group (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (k : Nat) :
    Finset (Fin 67) := by
  classical
  exact I.filter (fun a => p G I a = k)

private noncomputable def cover (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (x y : Fin 67) :
    Finset (Fin 67) := by
  classical
  exact I.filter (fun a => G.Adj a x ∧ G.Adj a y)

private theorem mem_group {a : Fin 67} {k : Nat} : a ∈ group G I k ↔ a ∈ I ∧ p G I a = k := by
  classical
  exact mem_filter

private theorem mem_cover {a x y : Fin 67} : a ∈ cover G I x y ↔ a ∈ I ∧ G.Adj a x ∧ G.Adj a y := by
  classical
  exact mem_filter

private theorem small (c : Context G I) {a x : Fin 67} (ha : a ∈ I) (hx : x ∈ R G I)
    (hax : G.Adj a x) : p G I a = 1 ∨ p G I a = 2 := by
  classical
  have hCap := eleven_anchor_private_size_le_three c.no14 c.indep c.size ha
  change p G I a ≤ 3 at hCap
  have hPos := c.positive a ha
  by_contra! h
  have hThree : p G I a = 3 := by omega
  have hZero := (eleven_anchor_link_caps c.fourFree c.no14 c.indep c.size ha).2.2.2 hThree
  have hm : x ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hx, hax⟩
  have := card_pos.mpr ⟨x, hm⟩
  omega

private theorem dominated (c : Context G I) {x : Fin 67} (hx : x ∈ R G I) :
    ∃ a ∈ I, G.Adj a x := by
  obtain ⟨a, ha, hxa⟩ := c.localI.1 x (mem_residue.mp hx).1
  exact ⟨a, ha, hxa.symm⟩

private theorem triangle_forbids_cover (c : Context G I) {a x y z : Fin 67}
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z) : False := by
  classical
  have hTri : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  apply c.fourFree _ (hTri.insert (a := a) ?_)
  intro v hv
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

private theorem two_link (c : Context G I) {a x y : Fin 67} (hx : x ∈ R G I) (hy : y ∈ R G I)
    (hxy : x ≠ y) (ha : a ∈ group G I 2) (hc : a ∈ cover G I x y) :
    tenAnchorLink (G := G) I a = {x, y} := by
  classical
  obtain ⟨haI, haP⟩ := mem_group.mp ha
  obtain ⟨_, hax, hay⟩ := mem_cover.mp hc
  have hSub : ({x, y} : Finset (Fin 67)) ⊆ tenAnchorLink (G := G) I a :=
    insert_subset (mem_filter.mpr ⟨hx, hax⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy, hay⟩))
  have hCap := (eleven_anchor_link_caps c.fourFree c.no14 c.indep c.size haI).2.2.1 haP
  exact (eq_of_subset_of_card_le hSub (by simpa [hxy] using hCap)).symm

private theorem two_cover_misses (c : Context G I) {a x y z : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hz : z ∈ R G I) (hxy : x ≠ y)
    (hzx : z ≠ x) (hzy : z ≠ y) (ha : a ∈ group G I 2) (hc : a ∈ cover G I x y) :
    ¬ G.Adj a z := by
  classical
  intro h
  have hm : z ∈ tenAnchorLink (G := G) I a := mem_filter.mpr ⟨hz, h⟩
  rw [two_link c hx hy hxy ha hc] at hm
  simp [hzx, hzy] at hm

private theorem cover_forced (c : Context G I) {x y : Fin 67} (hx : x ∈ R G I) (hy : y ∈ R G I)
    (hf : ElevenAnchorForcedEdge G (R G I) x y) : (cover G I x y).Nonempty := by
  obtain ⟨a, ha, hax, hay⟩ := eleven_anchor_forced_edge_common c.no14 c.indep c.size hx hy hf
  exact ⟨a, mem_cover.mpr ⟨ha, hax, hay⟩⟩

private theorem cover_without_one (c : Context G I) {x y : Fin 67} (hx : x ∈ R G I) (hy : y ∈ R G I)
    (hf : ElevenAnchorForcedEdge G (R G I) x y)
    (hNo : ∀ a ∈ cover G I x y, a ∉ group G I 1) :
    cover G I x y ⊆ group G I 2 ∧ 2 ≤ (cover G I x y).card := by
  classical
  have hSub : cover G I x y ⊆ group G I 2 := by
    intro a ha
    obtain ⟨haI, hax, _⟩ := mem_cover.mp ha
    have hp := (small c haI hx hax).resolve_left (fun h => hNo a ha (mem_group.mpr ⟨haI, h⟩))
    exact mem_group.mpr ⟨haI, hp⟩
  obtain ⟨a, ha⟩ := cover_forced c hx hy hf
  obtain ⟨haI, hax, hay⟩ := mem_cover.mp ha
  have hP := (mem_group.mp (hSub ha)).2
  change (privateGroup (G := G) I a).card = 2 at hP
  have hxT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a (mem_filter.mpr ⟨hx, hax⟩)
  have hyT := ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a (mem_filter.mpr ⟨hy, hay⟩)
  have hSize := c.size
  obtain ⟨b, hb, hxb, hyb⟩ :=
    (local_anchor_near_saturated_untouched_pair c.no14 c.indep haI (by omega) hxT hyT hf.1.ne).resolve_left
      (fun hb => hb.2 ⟨a, hax, hay⟩)
  exact ⟨hSub, one_lt_card.mpr ⟨a, ha, b, mem_cover.mpr ⟨mem_of_mem_erase hb, hxb.symm, hyb.symm⟩,
    (mem_erase.mp hb).1.symm⟩⟩

private theorem two_covers_disjoint (c : Context G I) {x y z w : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hz : z ∈ R G I) (hxy : x ≠ y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hSub : cover G I x y ⊆ group G I 2) :
    Disjoint (cover G I x y) (cover G I z w) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact two_cover_misses c hx hy hz hxy hzx hzy (hSub ha) ha (mem_cover.mp hb).2.1

private noncomputable def weight (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (a : Fin 67) : Nat :=
  (if p G I a = 1 then 2 else 0) + (if p G I a = 2 then 1 else 0)

/-- A forced edge needs a size-one link or at least two size-two links. -/
private theorem cover_weight (c : Context G I) {x y : Fin 67} (hx : x ∈ R G I) (hy : y ∈ R G I)
    (hf : ElevenAnchorForcedEdge G (R G I) x y) : 2 ≤ ∑ a ∈ cover G I x y, weight G I a := by
  classical
  by_cases hOne : ∃ a ∈ cover G I x y, a ∈ group G I 1
  · obtain ⟨a, ha, hp⟩ := hOne
    have hOne' := (mem_group.mp hp).2
    have h := single_le_sum (f := weight G I) (fun _ _ => Nat.zero_le _) ha
    simpa [weight, hOne'] using h
  · have hNo : ∀ a ∈ cover G I x y, a ∉ group G I 1 := fun a ha hb => hOne ⟨a, ha, hb⟩
    obtain ⟨hSub, hTwo⟩ := cover_without_one c hx hy hf hNo
    have hEach (a : Fin 67) (ha : a ∈ cover G I x y) : weight G I a = 1 := by
      have := (mem_group.mp (hSub ha)).2
      simp [weight, this]
    rwa [sum_congr rfl hEach, sum_const, smul_eq_mul, mul_one]

private theorem all_weight : (∑ a ∈ I, weight G I a) = 2 * (group G I 1).card + (group G I 2).card := by
  classical
  simp [weight, sum_add_distrib, ← sum_filter, group, Nat.mul_comm]

private theorem forced_triangle_impossible (c : Context G I) {x y z : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hz : z ∈ R G I)
    (hxy : ElevenAnchorForcedEdge G (R G I) x y) (hxz : ElevenAnchorForcedEdge G (R G I) x z)
    (hyz : ElevenAnchorForcedEdge G (R G I) y z)
    (hBudget : 2 * (group G I 1).card + (group G I 2).card ≤ 4) : False := by
  classical
  let A := cover G I x y
  let B := cover G I x z
  let C := cover G I y z
  have ha := cover_weight c hx hy hxy
  have hb := cover_weight c hx hz hxz
  have hc := cover_weight c hy hz hyz
  have hK {a : Fin 67} := triangle_forbids_cover c (a := a) hxy.1 hxz.1 hyz.1
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ hA hB => hK
    (mem_cover.mp hA).2.1 (mem_cover.mp hA).2.2 (mem_cover.mp hB).2.2
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun _ hA hC => hK
    (mem_cover.mp hA).2.1 (mem_cover.mp hA).2.2 (mem_cover.mp hC).2.2
  have hBC : Disjoint B C := Finset.disjoint_left.mpr fun _ hB hC => hK
    (mem_cover.mp hB).2.1 (mem_cover.mp hC).2.1 (mem_cover.mp hB).2.2
  have hSub : (A ∪ B) ∪ C ⊆ I := by
    intro a ha'
    simp only [mem_union] at ha'
    rcases ha' with (hA | hB) | hC
    · exact (mem_cover.mp hA).1
    · exact (mem_cover.mp hB).1
    · exact (mem_cover.mp hC).1
  have hBoth : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hSum := sum_le_sum_of_subset_of_nonneg hSub (f := weight G I) (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hBoth, sum_union hAB, all_weight] at hSum
  change 2 ≤ ∑ a ∈ A, weight G I a at ha
  change 2 ≤ ∑ a ∈ B, weight G I a at hb
  change 2 ≤ ∑ a ∈ C, weight G I a at hc
  omega

private theorem two_covers_fill (c : Context G I) {x y z w : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hz : z ∈ R G I) (hw : w ∈ R G I)
    (hxy : ElevenAnchorForcedEdge G (R G I) x y) (hzw : ElevenAnchorForcedEdge G (R G I) z w)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (hNo : ∀ a ∈ cover G I x y, a ∉ group G I 1)
    (hNo' : ∀ a ∈ cover G I z w, a ∉ group G I 1) :
    (cover G I x y ∪ cover G I z w ⊆ group G I 2) ∧
      4 ≤ (cover G I x y ∪ cover G I z w).card := by
  classical
  obtain ⟨hSub, hTwo⟩ := cover_without_one c hx hy hxy hNo
  obtain ⟨hSub', hTwo'⟩ := cover_without_one c hz hw hzw hNo'
  refine ⟨union_subset hSub hSub', ?_⟩
  rw [card_union_of_disjoint (two_covers_disjoint c hx hy hz hxy.1.ne hzx hzy hSub)]
  omega

private theorem group_zero_no_cover (hZero : (group G I 1).card = 0) {x y : Fin 67} :
    ∀ a ∈ cover G I x y, a ∉ group G I 1 := by
  rw [card_eq_zero.mp hZero]
  simp

private theorem two_covers_obstruct_domination (c : Context G I) {x y z w t : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hz : z ∈ R G I) (hw : w ∈ R G I)
    (ht : t ∈ R G I)
    (hxy : ElevenAnchorForcedEdge G (R G I) x y) (hzw : ElevenAnchorForcedEdge G (R G I) z w)
    (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) (hty : t ≠ y) (htz : t ≠ z) (htw : t ≠ w)
    (hZero : (group G I 1).card = 0) (hFour : (group G I 2).card = 4) : False := by
  classical
  obtain ⟨hSub, hCard⟩ := two_covers_fill c hx hy hz hw hxy hzw hzx hzy
    (group_zero_no_cover hZero) (group_zero_no_cover hZero)
  have hFill := eq_of_subset_of_card_le hSub (by omega)
  obtain ⟨a, ha, hat⟩ := dominated c ht
  have haP := (small c ha ht hat).resolve_left
    (fun h => group_zero_no_cover (x := t) (y := t) hZero a
      (mem_cover.mpr ⟨ha, hat, hat⟩) (mem_group.mpr ⟨ha, h⟩))
  have haG := mem_group.mpr ⟨ha, haP⟩
  rcases mem_union.mp (hFill.symm ▸ haG) with hA | hB
  · exact two_cover_misses c hx hy ht hxy.1.ne htx hty haG hA hat
  · exact two_cover_misses c hz hw ht hzw.1.ne htz htw haG hB hat

private theorem cover_eq_group_two (c : Context G I) {x y : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hxy : ElevenAnchorForcedEdge G (R G I) x y)
    (hNo : ∀ a ∈ cover G I x y, a ∉ group G I 1)
    (hCount : (group G I 2).card = 2) :
    cover G I x y = group G I 2 := by
  obtain ⟨hSub, hCard⟩ := cover_without_one c hx hy hxy hNo
  exact eq_of_subset_of_card_le hSub (by omega)

private theorem unique_of_only (c : Context G I) {a x : Fin 67} (hx : x ∈ R G I)
    (hOnly : ∀ b ∈ I, G.Adj b x → b = a) :
    x ∈ ordinaryUnique (G := G) I (R G I) a := by
  classical
  obtain ⟨b, hb, hbx⟩ := dominated c hx
  have hba := hOnly b hb hbx
  subst b
  refine mem_filter.mpr ⟨hx, ?_⟩
  ext b
  simp only [mem_ordinaryNeighbors, mem_singleton]
  exact ⟨fun ⟨hb, hbAdj⟩ => hOnly b hb hbAdj.symm, fun h => h.symm ▸ ⟨hb, hbx.symm⟩⟩

private theorem three_unique_impossible (c : Context G I) {a x y z : Fin 67} (ha : a ∈ I)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : x ∈ ordinaryUnique (G := G) I (R G I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (R G I) a)
    (hz : z ∈ ordinaryUnique (G := G) I (R G I) a) : False := by
  classical
  have h := card_le_card (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
  have hCap := eleven_anchor_unique_le_two c.fourFree c.localI ha
  change (ordinaryUnique (G := G) I (R G I) a).card ≤ 2 at hCap
  simp only [card_insert_of_notMem (by simp [hxy, hxz] : x ∉ ({y, z} : Finset (Fin 67))),
    card_pair hyz] at h
  omega

private theorem fork_mass_one_two (c : Context G I) {a x y z u v : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hz : z ∈ R G I) (hu : u ∈ R G I) (hv : v ∈ R G I)
    (hxz : ElevenAnchorForcedEdge G (R G I) x z) (hyz : ElevenAnchorForcedEdge G (R G I) y z)
    (hxy : G.Adj x y) (hOne : group G I 1 = {a}) (hTwo : (group G I 2).card = 2)
    (haxz : a ∈ cover G I x z)
    (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (huv : u ≠ v) : False := by
  classical
  obtain ⟨ha, hax, haz⟩ := mem_cover.mp haxz
  have hAy : ¬ G.Adj a y := fun hay => triangle_forbids_cover c hxy hxz.1 hyz.1 hax hay haz
  have hFill := cover_eq_group_two c hy hz hyz (fun b hb hbOne => by
    have h : b = a := mem_singleton.mp (hOne ▸ hbOne)
    subst b
    exact hAy (mem_cover.mp hb).2.1) hTwo
  have hUni (w : Fin 67) (hw : w ∈ R G I) (hwy : w ≠ y) (hwz : w ≠ z) :
      w ∈ ordinaryUnique (G := G) I (R G I) a := by
    apply unique_of_only c hw
    intro b hb hbw
    rcases small c hb hw hbw with h | h
    · exact mem_singleton.mp (hOne ▸ mem_group.mpr ⟨hb, h⟩)
    · have hb' := mem_group.mpr ⟨hb, h⟩
      exact (two_cover_misses c hy hz hw hyz.1.ne hwy hwz hb' (hFill.symm ▸ hb') hbw).elim
  exact three_unique_impossible c ha hux.symm hvx.symm huv
    (hUni x hx hxy.ne hxz.1.ne) (hUni u hu huy huz) (hUni v hv hvy hvz)

private theorem fork_one_two_impossible (c : Context G I) {x y z u v : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hz : z ∈ R G I) (hu : u ∈ R G I) (hv : v ∈ R G I)
    (hxz : ElevenAnchorForcedEdge G (R G I) x z) (hyz : ElevenAnchorForcedEdge G (R G I) y z)
    (hxy : G.Adj x y) (hOne : (group G I 1).card = 1) (hTwo : (group G I 2).card = 2)
    (hux : u ≠ x) (huy : u ≠ y) (huz : u ≠ z)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) (huv : u ≠ v) : False := by
  classical
  obtain ⟨a, hA⟩ := card_eq_one.mp hOne
  by_cases haxz : a ∈ cover G I x z
  · exact fork_mass_one_two c hx hy hz hu hv hxz hyz hxy hA hTwo haxz hux huy huz hvx hvy hvz huv
  by_cases hayz : a ∈ cover G I y z
  · exact fork_mass_one_two c hy hx hz hu hv hyz hxz hxy.symm hA hTwo hayz huy hux huz hvy hvx hvz huv
  obtain ⟨hSub, hCard⟩ := two_covers_fill c hx hz hy hz hxz hyz hxy.ne.symm hyz.1.ne
    (fun b hb hb' => haxz (mem_singleton.mp (hA ▸ hb') ▸ hb))
    (fun b hb hb' => hayz (mem_singleton.mp (hA ▸ hb') ▸ hb))
  have := card_le_card hSub
  omega

private theorem anchor_mem_ordinary {a x : Fin 67} (ha : a ∈ I) (h : G.Adj a x) :
    a ∈ ordinaryNeighbors (G := G) I x := mem_ordinaryNeighbors.mpr ⟨ha, h.symm⟩

private theorem pair_independent {v w : Fin 67} (h : ¬ G.Adj v w) :
    G.IsIndepSet ({v, w} : Finset (Fin 67)) := by
  intro x hx y hy hne hxy
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hne rfl
  · exact h hxy
  · exact h hxy.symm
  · exact hne rfl

private theorem fork_two_ones_miss (c : Context G I) {a b x z w : Fin 67}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hp : p G I a = 1)
    (hx : x ∈ R G I) (hz : z ∈ R G I) (hw : w ∈ R G I) (hzw : ¬ G.Adj z w) (hzw' : z ≠ w)
    (hzx : G.Adj z x) (haz : G.Adj a z) (hbz : G.Adj b z) (hbx : ¬ G.Adj b x)
    (hSmall : ∀ j ∈ I, ∀ u ∈ R G I, G.Adj j u → j = a ∨ j = b) :
    ¬ G.Adj a w := by
  classical
  intro haw
  let U := ordinaryUnique (G := G) I (R G I) a
  have hxU : x ∈ U := unique_of_only c hx (fun j hj hjx =>
    (hSmall j hj x hx hjx).resolve_right (fun he => hbx (he ▸ hjx)))
  have hzU : z ∉ U := by
    intro hz'
    have hEq := (mem_filter.mp hz').2
    have hbN := anchor_mem_ordinary hb hbz
    exact hab.symm (by simpa only [hEq, mem_singleton] using hbN)
  have hJ : ({z, w} : Finset (Fin 67)) ⊆ tenAnchorLink (G := G) I a :=
    insert_subset (mem_filter.mpr ⟨hz, haz⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw, haw⟩))
  let J := ({z, w} : Finset (Fin 67)) \ U
  have hJS : J ⊆ tenAnchorLink (G := G) I a \ U := by
    intro v hv
    exact mem_sdiff.mpr ⟨hJ (mem_sdiff.mp hv).1, (mem_sdiff.mp hv).2⟩
  have hI : G.IsIndepSet J := (pair_independent (G := G) hzw).mono (coe_subset.mpr sdiff_subset)
  have hBudget := eleven_anchor_link_unique_budget c.fourFree c.no14 c.indep c.size ha hJS hI
  -- The unique vertex x and the pair z,w require three link slots in total.
  have hxw : x ≠ w := by
    intro he
    subst w
    exact hzw hzx
  have hq : 1 ≤ U.card := card_pos.mpr ⟨x, hxU⟩
  have hCard : (2 : Nat) ≤ J.card + U.card - 1 := by
    by_cases hwU : w ∈ U
    · have hU : 2 ≤ U.card := one_lt_card.mpr ⟨x, hxU, w, hwU, hxw⟩
      have hJ' : 1 ≤ J.card := card_pos.mpr ⟨z, mem_sdiff.mpr ⟨by simp, hzU⟩⟩
      omega
    · have hJ' : 2 ≤ J.card := one_lt_card.mpr ⟨z, mem_sdiff.mpr ⟨by simp, hzU⟩,
        w, mem_sdiff.mpr ⟨by simp, hwU⟩, hzw'⟩
      omega
  change J.card + p G I a + U.card ≤ 3 at hBudget
  omega

private theorem fork_two_ones_impossible (c : Context G I) {x y z w : Fin 67}
    (hx : x ∈ R G I) (hy : y ∈ R G I) (hz : z ∈ R G I) (hw : w ∈ R G I)
    (hxz : ElevenAnchorForcedEdge G (R G I) x z) (hyz : ElevenAnchorForcedEdge G (R G I) y z)
    (hxy : G.Adj x y) (hzw : ¬ G.Adj z w) (hzw' : z ≠ w)
    (hOne : (group G I 1).card = 2) (hTwo : (group G I 2).card = 0) : False := by
  classical
  have hAll {j u : Fin 67} (hj : j ∈ I) (hu : u ∈ R G I) (hju : G.Adj j u) :
      j ∈ group G I 1 := by
    refine mem_group.mpr ⟨hj, (small c hj hu hju).resolve_right ?_⟩
    intro hp
    have hm := mem_group.mpr ⟨hj, hp⟩
    rw [card_eq_zero.mp hTwo] at hm
    simp at hm
  obtain ⟨a, ha'⟩ := cover_forced c hx hz hxz
  obtain ⟨b, hb'⟩ := cover_forced c hy hz hyz
  obtain ⟨ha, hax, haz⟩ := mem_cover.mp ha'
  obtain ⟨hb, hby, hbz⟩ := mem_cover.mp hb'
  have hay : ¬ G.Adj a y := fun h => triangle_forbids_cover c hxy hxz.1 hyz.1 hax h haz
  have hbx : ¬ G.Adj b x := fun h => triangle_forbids_cover c hxy hxz.1 hyz.1 h hby hbz
  have hab : a ≠ b := fun he => hay (he.symm ▸ hby)
  have hA := hAll ha hx hax
  have hB := hAll hb hy hby
  have hPair : ({a, b} : Finset (Fin 67)) = group G I 1 :=
    eq_of_subset_of_card_le (insert_subset hA (singleton_subset_iff.mpr hB))
      (by rw [card_pair hab, hOne])
  have hSmall (j) (hj : j ∈ I) (u) (hu : u ∈ R G I) (hju : G.Adj j u) :
      j = a ∨ j = b := by
    simpa only [← hPair, mem_insert, mem_singleton] using hAll hj hu hju
  obtain ⟨j, hj, hjw⟩ := dominated c hw
  rcases hSmall j hj w hw hjw with rfl | rfl
  · exact fork_two_ones_miss c ha hb hab (mem_group.mp hA).2 hx hz hw hzw hzw'
      hxz.1.symm haz hbz hbx hSmall hjw
  · exact fork_two_ones_miss c hb ha hab.symm (mem_group.mp hB).2 hy hz hw hzw hzw'
      hyz.1.symm hbz haz hay (fun j hj u hu hju => (hSmall j hj u hu hju).symm) hjw

private theorem center_ordinary_cap (c : Context G I) {t : Fin 67}
    (ht : t ∈ R G I) (hR : (R G I).card = 5) (hAll : ∀ x ∈ R G I, x ≠ t → G.Adj t x) :
    (group G I 3).card + (ordinaryNeighbors (G := G) I t).card ≤ 9 := by
  classical
  have hSub : (R G I).erase t ⊆ (R G I).filter (G.Adj t) :=
    fun _ hx => mem_filter.mpr ⟨mem_of_mem_erase hx, hAll _ (mem_of_mem_erase hx) (ne_of_mem_erase hx)⟩
  have hDeg := card_le_card hSub
  rw [card_erase_of_mem ht, hR] at hDeg
  have hPriv := eleven_anchor_saturated_private_degree c.no14 c.indep c.size ht
  change (group G I 3).card ≤ ∑ a ∈ I, ((privateGroup (G := G) I a).filter (G.Adj t)).card at hPriv
  have hCap := eleven_anchor_residue_pointwise_cap (I := I) c.fourFree c.no14 t
  change ((R G I).filter (G.Adj t)).card + (ordinaryNeighbors (G := G) I t).card +
      (∑ a ∈ I, ((privateGroup (G := G) I a).filter (G.Adj t)).card) ≤ 13 at hCap
  omega

/-- With no bare edge at its unique contact, a size-two group must touch
all four other residual vertices. -/
private theorem p2_unique_no_bare_cost (c : Context G I) {b t : Fin 67}
    (hb : b ∈ group G I 2) (ht : t ∈ ordinaryUnique (G := G) I (R G I) b)
    (hNoBare : ∀ x ∈ R G I, ¬ Bare G t x) (hR : (R G I).card = 5) :
    4 ≤ crossContacts (G := G) I (R G I) b := by
  classical
  let P := privateGroup (G := G) I b
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G t)
  let W := T \ insert t B
  obtain ⟨hSize, _, hW⟩ := eleven_anchor_untouched_unique_split c.no14 c.indep c.size
    (mem_group.mp hb).1 ht
  change T.card = W.card + B.card + 1 at hSize
  have hp : P.card = 2 := (mem_group.mp hb).2
  have hB : B.card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun x hx =>
    hNoBare x (mem_tenAnchorUntouched.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2))
  have hW' : W.card = 0 := by
    by_contra! hPos
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hPos)
    have h := hW {y} (singleton_subset_iff.mpr hy) (by simp)
    change P.card + ({y} : Finset (Fin 67)).card ≤ 2 at h
    rw [hp, card_singleton] at h
    omega
  have hCost := ten_anchor_untouched_add_cross (G := G) (I := I) b
  change (R G I).card ≤ T.card + crossContacts (G := G) I (R G I) b at hCost
  omega

private theorem windmill_one_covers_pair (c : Context G I) {a t x y u v : Fin 67}
    (ht : t ∈ R G I) (hx : x ∈ R G I) (hy : y ∈ R G I) (hu : u ∈ R G I) (hv : v ∈ R G I)
    (hxy : ElevenAnchorForcedEdge G (R G I) x y) (huv : ElevenAnchorForcedEdge G (R G I) u v)
    (htx : t ≠ x) (hty : t ≠ y) (hux : u ≠ x) (huy : u ≠ y)
    (htu : G.Adj t u) (htv : G.Adj t v)
    (hOne : group G I 1 = {a}) (hTwo : (group G I 2).card = 2) :
    a ∈ cover G I x y := by
  classical
  by_contra hNot
  have hFill := cover_eq_group_two c hx hy hxy (fun b hb hg =>
    hNot (mem_singleton.mp (hOne ▸ hg) ▸ hb)) hTwo
  have hOnly (z : Fin 67) (hz : z ∈ R G I) (hzx : z ≠ x) (hzy : z ≠ y)
      (j : Fin 67) (hj : j ∈ I) (hjz : G.Adj j z) : j = a := by
    rcases small c hj hz hjz with h | h
    · exact mem_singleton.mp (hOne ▸ mem_group.mpr ⟨hj, h⟩)
    · have hg := mem_group.mpr ⟨hj, h⟩
      exact (two_cover_misses c hx hy hz hxy.1.ne hzx hzy hg (hFill.symm ▸ hg) hjz).elim
  obtain ⟨b, hb, hbt⟩ := dominated c ht
  obtain ⟨j, hjc⟩ := cover_forced c hu hv huv
  obtain ⟨hj, hju, hjv⟩ := mem_cover.mp hjc
  have hba := hOnly t ht htx hty b hb hbt
  have hja := hOnly u hu hux huy j hj hju
  subst b
  subst j
  exact triangle_forbids_cover c htu htv huv.1 hbt hju hjv

private theorem windmill_cross_budget (c : Context G I) {b t : Fin 67}
    (hR : (R G I).card = 5) (hTwo : (group G I 2).card = 2) (hThree : (group G I 3).card = 8)
    (hb : b ∈ group G I 2) (ht : t ∈ ordinaryUnique (G := G) I (R G I) b)
    (hNoBare : ∀ w ∈ R G I, ¬ Bare G t w) :
    46 ≤ ∑ j ∈ I, crossContacts (G := G) I (R G I) j := by
  classical
  let cost := fun j => crossContacts (G := G) I (R G I) j
  have hSb := p2_unique_no_bare_cost c hb ht hNoBare hR
  have hSum2 := sum_le_sum (s := (group G I 2).erase b) (f := fun _ => (2 : Nat)) (g := cost)
    (fun j hj => by
      obtain ⟨hjI, hjP⟩ := mem_group.mp (mem_of_mem_erase hj)
      have h := eleven_anchor_size_two_cross_cost c.fourFree c.no14 c.indep c.size hjI hjP
      rwa [hR] at h)
  simp only [sum_const, smul_eq_mul, card_erase_of_mem hb, hTwo] at hSum2
  have hSplit := sum_erase_add (group G I 2) cost hb
  have hSum3 := sum_le_sum (s := group G I 3) (f := fun _ => (5 : Nat)) (g := cost)
    (fun j hj => by
      obtain ⟨hjI, hjP⟩ := mem_group.mp hj
      have h := eleven_anchor_size_three_cross_cost c.fourFree c.no14 c.indep c.size hjI hjP
      dsimp only at h
      rw [hR] at h
      exact (le_max_left _ _).trans h)
  simp only [sum_const, smul_eq_mul, hThree] at hSum3
  have hDis : Disjoint (group G I 2) (group G I 3) := Finset.disjoint_left.mpr fun j hj hj' => by
    have h := (mem_group.mp hj).2
    have h' := (mem_group.mp hj').2
    omega
  have hSub : group G I 2 ∪ group G I 3 ⊆ I :=
    union_subset (fun _ hj => (mem_group.mp hj).1) (fun _ hj => (mem_group.mp hj).1)
  have hSum := sum_le_sum_of_subset_of_nonneg (f := cost) hSub (fun _ _ _ => Nat.zero_le _)
  rw [sum_union hDis] at hSum
  change 4 ≤ cost b at hSb
  change 46 ≤ ∑ j ∈ I, cost j
  omega

private theorem windmill_unique_sum {a b t : Fin 67} (ha : a ∈ I) (hb : b ∈ I)
    (hab : a ≠ b) (ht : t ∈ ordinaryUnique (G := G) I (R G I) b)
    (hLink : ∀ x ∈ R G I, x ≠ t → G.Adj a x) :
    (∑ j ∈ I, (ordinaryUnique (G := G) I (R G I) j).card) ≤
      (ordinaryUnique (G := G) I (R G I) a).card + 1 := by
  classical
  let U := fun j => ordinaryUnique (G := G) I (R G I) j
  have hOne (j : Fin 67) (hja : j ≠ a) : U j ⊆ {t} := by
    intro x hx
    obtain ⟨hxR, hxEq⟩ := mem_filter.mp hx
    apply mem_singleton.mpr
    by_contra hne
    have h := anchor_mem_ordinary ha (hLink x hxR hne)
    rw [hxEq, mem_singleton] at h
    exact hja h.symm
  have hb' : b ∈ I.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hNone (j : Fin 67) (hj : j ∈ (I.erase a).erase b) : (U j).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' := mem_singleton.mp (hOne j (ne_of_mem_erase (mem_of_mem_erase hj)) hx)
    subst x
    have hEq := (mem_filter.mp hx).2
    have hEq' := (mem_filter.mp ht).2
    have hSame : ({j} : Finset (Fin 67)) = {b} := hEq.symm.trans hEq'
    exact (ne_of_mem_erase hj) (singleton_inj.mp hSame)
  have hRest : ∑ j ∈ (I.erase a).erase b, (U j).card = 0 :=
    sum_eq_zero hNone
  have hSplit := sum_erase_add I (fun j => (U j).card) ha
  have hSplit' := sum_erase_add (I.erase a) (fun j => (U j).card) hb'
  have hbC := card_le_card (hOne b hab.symm)
  rw [card_singleton] at hbC
  change (∑ j ∈ I, (U j).card) ≤ (U a).card + 1
  omega

open Classical in
private theorem windmill_one_two_impossible (c : Context G I) {t x y u v : Fin 67}
    (ht : t ∈ R G I) (hx : x ∈ R G I) (hy : y ∈ R G I) (hu : u ∈ R G I) (hv : v ∈ R G I)
    (hxy : ElevenAnchorForcedEdge G (R G I) x y) (huv : ElevenAnchorForcedEdge G (R G I) u v)
    (htx : t ≠ x) (hty : t ≠ y) (htu : t ≠ u) (htv : t ≠ v)
    (hux : u ≠ x) (huy : u ≠ y) (hxv : x ≠ v)
    (hAll : ∀ z ∈ R G I, z ≠ t → G.Adj t z)
    (hPeripheral : ∀ z ∈ R G I, z ≠ t → z = x ∨ z = y ∨ z = u ∨ z = v)
    (hNoBare : ∀ z ∈ R G I, ¬ Bare G t z)
    (hR : (R G I).card = 5) (hE : (G.induce (R G I : Set (Fin 67))).edgeFinset.card = 6)
    (hOne : (group G I 1).card = 1) (hTwo : (group G I 2).card = 2)
    (hThree : (group G I 3).card = 8) : False := by
  classical
  obtain ⟨a, hA⟩ := card_eq_one.mp hOne
  have hAxy := windmill_one_covers_pair c ht hx hy hu hv hxy huv htx hty hux huy
    (hAll u hu htu.symm) (hAll v hv htv.symm) hA hTwo
  have hAuv := windmill_one_covers_pair c ht hu hv hx hy huv hxy htu htv hux.symm hxv
    (hAll x hx htx.symm) (hAll y hy hty.symm) hA hTwo
  obtain ⟨ha, hax, hay⟩ := mem_cover.mp hAxy
  obtain ⟨_, hau, hav⟩ := mem_cover.mp hAuv
  have hat : ¬ G.Adj a t := fun h => triangle_forbids_cover c (hAll x hx htx.symm)
    (hAll y hy hty.symm) hxy.1 h hax hay
  have hp : p G I a = 1 := (mem_group.mp (hA.symm ▸ mem_singleton_self a)).2
  obtain ⟨b, hb, hbt⟩ := dominated c ht
  have hab : a ≠ b := fun h => hat (h.symm ▸ hbt)
  have hbP := (small c hb ht hbt).resolve_left
    (fun h => hab.symm (mem_singleton.mp (hA ▸ mem_group.mpr ⟨hb, h⟩)))
  have hCap := center_ordinary_cap c ht hR hAll
  rw [hThree] at hCap
  have hbU : t ∈ ordinaryUnique (G := G) I (R G I) b :=
    unique_of_only c ht fun j hj hjt =>
      card_le_one.mp (by omega) j (anchor_mem_ordinary hj hjt) b (anchor_mem_ordinary hb hbt)
  have hCosts := windmill_cross_budget c hR hTwo hThree (mem_group.mpr ⟨hb, hbP⟩) hbU hNoBare
  have hBudget := eleven_anchor_physical_degree_and_ordinary_budget c.fourFree c.no14 c.localI
  dsimp only at hBudget
  rw [hR, hE] at hBudget
  have hLink (j : Fin 67) (hj : j ∈ R G I) (hjt : j ≠ t) : G.Adj a j := by
    rcases hPeripheral j hj hjt with rfl | rfl | rfl | rfl <;> assumption
  have hUnique := windmill_unique_sum ha hb hab hbU hLink
  let U := ordinaryUnique (G := G) I (R G I) a
  have hLow : 2 ≤ U.card := by
    have hD := hBudget.2.2
    have hQ := hBudget.2.1
    change 12 + (∑ x ∈ R G I, (ordinaryNeighbors (G := G) I x).card) +
      (∑ j ∈ I, crossContacts (G := G) I (R G I) j) ≤ 65 at hD
    change 10 ≤ (∑ x ∈ R G I, (ordinaryNeighbors (G := G) I x).card) +
      (∑ j ∈ I, (ordinaryUnique (G := G) I (R G I) j).card) at hQ
    change _ ≤ U.card + 1 at hUnique
    omega
  have hCapU := eleven_anchor_unique_le_two c.fourFree c.localI ha
  have hSub : (R G I).erase t ⊆ tenAnchorLink (G := G) I a :=
    fun j hj => mem_filter.mpr ⟨mem_of_mem_erase hj, hLink j (mem_of_mem_erase hj) (ne_of_mem_erase hj)⟩
  have hLarge := card_le_card hSub
  rw [card_erase_of_mem ht, hR] at hLarge
  have hExists : (tenAnchorLink (G := G) I a \ U).Nonempty := by
    by_contra h
    have hSmall' := card_le_card (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h) :
      tenAnchorLink (G := G) I a ⊆ U)
    change U.card ≤ 2 at hCapU
    omega
  obtain ⟨j, hj⟩ := hExists
  have hLast := eleven_anchor_link_unique_budget c.fourFree c.no14 c.indep c.size ha
    (singleton_subset_iff.mpr hj) (by simp)
  change ({j} : Finset (Fin 67)).card + p G I a + U.card ≤ 3 at hLast
  rw [card_singleton, hp] at hLast
  omega

private def shape (i : Fin 14) : SimpleGraph (Fin 5) :=
  (atlasGraphOfRows (n := 5) (atlasLevel5Rows[i.val]?.getD #[]))ᶜ

private instance shapeDecidable (i : Fin 14) : DecidableRel (shape i).Adj := by
  unfold shape
  infer_instance

private theorem shape_cases : ∀ i : Fin 14, i.val ∈ elevenResidueAtlasGood5 →
    (shape i).edgeFinset.card = 6 → i = 5 ∨ i = 8 ∨ i = 10 := by
  decide +kernel

private structure Label (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (i : Fin 14) where
  f : Fin 5 ≃ (R G I : Set (Fin 67))
  adj : ∀ x y : Fin 5, G.Adj (f x).val (f y).val ↔ (shape i).Adj x y

private abbrev Label.v {i : Fin 14} (l : Label G I i) (j : Fin 5) : Fin 67 := (l.f j).val

private theorem Label.mem {i : Fin 14} (l : Label G I i) (j : Fin 5) : l.v j ∈ R G I :=
  (l.f j).property

private theorem Label.ne {i : Fin 14} (l : Label G I i) {j k : Fin 5} (h : j ≠ k) :
    l.v j ≠ l.v k := fun he => h (l.f.injective (Subtype.ext he))

private theorem Label.surj {i : Fin 14} (l : Label G I i) {v : Fin 67} (hv : v ∈ R G I) :
    ∃ j : Fin 5, l.v j = v := ⟨l.f.symm ⟨v, hv⟩,
      congrArg Subtype.val (l.f.apply_symm_apply ⟨v, hv⟩)⟩

private theorem Label.forced {i : Fin 14} (l : Label G I i) {x y : Fin 5} (a b : Fin 5)
    (hxy : (shape i).Adj x y) (hax : (shape i).Adj a x) (hay : (shape i).Adj a y)
    (hxb : ¬ (shape i).Adj x b) (hyb : ¬ (shape i).Adj y b) :
    ElevenAnchorForcedEdge G (R G I) (l.v x) (l.v y) := by
  refine ⟨(l.adj x y).mpr hxy, ⟨l.v a, l.mem a, (l.adj a x).mpr hax, (l.adj a y).mpr hay⟩,
    {l.v b}, singleton_subset_iff.mpr (l.mem b), by simp, by simp, ?_⟩
  intro j hj
  obtain rfl := mem_singleton.mp hj
  exact ⟨fun h => hxb ((l.adj x b).mp h), fun h => hyb ((l.adj y b).mp h)⟩

private def Profiles (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) : Prop :=
  ((group G I 1).card = 2 ∧ (group G I 2).card = 0 ∧ (group G I 3).card = 9) ∨
  ((group G I 1).card = 1 ∧ (group G I 2).card = 2 ∧ (group G I 3).card = 8) ∨
  ((group G I 1).card = 0 ∧ (group G I 2).card = 4 ∧ (group G I 3).card = 7)

private theorem label_ten (c : Context G I) (l : Label G I 10) (hP : Profiles G I) : False := by
  have h12 := l.forced (x := 1) (y := 2) 3 4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h13 := l.forced (x := 1) (y := 3) 2 4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h23 := l.forced (x := 2) (y := 3) 1 4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine forced_triangle_impossible c (l.mem 1) (l.mem 2) (l.mem 3) h12 h13 h23 ?_
  rcases hP with h | h | h <;> omega

private theorem label_eight (c : Context G I) (l : Label G I 8) (hP : Profiles G I) : False := by
  have h04 := l.forced (x := 0) (y := 4) 1 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h14 := l.forced (x := 1) (y := 4) 0 3 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h01 := (l.adj 0 1).mpr (by decide +kernel)
  rcases hP with h | h | h
  · exact fork_two_ones_impossible c (l.mem 0) (l.mem 1) (l.mem 4) (l.mem 2)
      h04 h14 h01 (fun h => (show ¬ (shape 8).Adj 4 2 by decide +kernel) ((l.adj 4 2).mp h))
      (l.ne (by decide)) h.1 h.2.1
  · exact fork_one_two_impossible c (l.mem 0) (l.mem 1) (l.mem 4) (l.mem 2) (l.mem 3)
      h04 h14 h01 h.1 h.2.1 (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide))
      (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide))
  · exact two_covers_obstruct_domination c (l.mem 0) (l.mem 4) (l.mem 1) (l.mem 4) (l.mem 2)
      h04 h14 (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide))
      (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide)) h.1 h.2.1

open Classical in
private theorem label_five (c : Context G I) (l : Label G I 5) (hP : Profiles G I)
    (hR : (R G I).card = 5) (hE : (G.induce (R G I : Set (Fin 67))).edgeFinset.card = 6) : False := by
  have h14 := l.forced (x := 1) (y := 4) 0 2 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h23 := l.forced (x := 2) (y := 3) 0 1 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hFull : ∀ j : Fin 5, j ≠ 0 → (shape 5).Adj 0 j := by decide +kernel
  have hAll (x) (hx : x ∈ R G I) (hxt : x ≠ l.v 0) : G.Adj (l.v 0) x := by
    obtain ⟨j, rfl⟩ := l.surj hx
    exact (l.adj 0 j).mpr (hFull j (fun he => hxt (congrArg l.v he)))
  rcases hP with h | h | h
  · obtain ⟨a, ha, hat⟩ := dominated c (l.mem 0)
    have hPos := card_pos.mpr ⟨a, anchor_mem_ordinary ha hat⟩
    have hCap := center_ordinary_cap c (l.mem 0) hR hAll
    have hNine := h.2.2
    omega
  · have hRest : ∀ j : Fin 5, j ≠ 0 → j = 1 ∨ j = 4 ∨ j = 2 ∨ j = 3 := by decide +kernel
    have hPeripheral (x) (hx : x ∈ R G I) (hxt : x ≠ l.v 0) :
        x = l.v 1 ∨ x = l.v 4 ∨ x = l.v 2 ∨ x = l.v 3 := by
      obtain ⟨j, rfl⟩ := l.surj hx
      rcases hRest j (fun he => hxt (congrArg l.v he)) with rfl | rfl | rfl | rfl <;> simp
    have hTriangles : ∀ j : Fin 5, (shape 5).Adj 0 j → ∃ k : Fin 5,
        (shape 5).Adj k 0 ∧ (shape 5).Adj k j := by decide +kernel
    have hBare (x) (hx : x ∈ R G I) : ¬ Bare G (l.v 0) x := by
      obtain ⟨j, rfl⟩ := l.surj hx
      intro h
      obtain ⟨k, hkt, hkj⟩ := hTriangles j ((l.adj 0 j).mp h.1)
      exact h.2 ⟨l.v k, (l.adj k 0).mpr hkt, (l.adj k j).mpr hkj⟩
    exact windmill_one_two_impossible c (l.mem 0) (l.mem 1) (l.mem 4) (l.mem 2) (l.mem 3)
      h14 h23 (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide))
      (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide)) hAll hPeripheral hBare hR hE
      h.1 h.2.1 h.2.2
  · exact two_covers_obstruct_domination c (l.mem 1) (l.mem 4) (l.mem 2) (l.mem 3) (l.mem 0)
      h14 h23 (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide))
      (l.ne (by decide)) (l.ne (by decide)) (l.ne (by decide)) h.1 h.2.1

open Classical in
private theorem groups_of_catalogue (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hCut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hR : (R G I).card = 5) (hE : (G.induce (R G I : Set (Fin 67))).edgeFinset.card = 6)
    (hG : G.CliqueFree 4) : (∀ a ∈ I, 1 ≤ p G I a) ∧ Profiles G I := by
  classical
  let C := fun j : Fin 4 => elevenAnchorGroupCount I (elevenAnchorPrivateSize G I) j
  have hEq (j : Fin 4) : (group G I j.val).card = C j := by
    congr 1
    ext a
    rw [mem_group, mem_filter]
    refine and_congr_right (fun ha => ?_)
    change (privateGroup (G := G) I a).card = j.val ↔ _
    rw [← eleven_anchor_private_size_eq hNo14 hI hSize ha]
    exact Fin.val_inj
  have hProfile := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize hCut
  dsimp only at hProfile
  rw [hR, hE] at hProfile
  change [∑ x ∈ univ \ I, min (bareContacts G I x) 2, 5, 6, C 0, C 1, C 2, C 3] ∈
    elevenAnchorProfiles73 at hProfile
  simp [elevenAnchorProfiles73] at hProfile
  have hZero : C 0 = 0 := by rcases hProfile with h | h | h <;> omega
  have hPositive (a) (ha : a ∈ I) : 1 ≤ p G I a := by
    by_contra! h
    have hm : a ∈ group G I 0 := mem_group.mpr ⟨ha, by omega⟩
    have hc := card_pos.mpr ⟨a, hm⟩
    have hE₀ := hEq 0
    change (group G I 0).card = C 0 at hE₀
    omega
  refine ⟨hPositive, ?_⟩
  have hE₁ := hEq 1
  have hE₂ := hEq 2
  have hE₃ := hEq 3
  change (group G I 1).card = C 1 at hE₁
  change (group G I 2).card = C 2 at hE₂
  change (group G I 3).card = C 3 at hE₃
  unfold Profiles
  rcases hProfile with h | h | h <;> omega

end

end FiveSix

open Classical in
/-- A five-vertex, six-edge residue cannot occur below the eleven-anchor
effective-contact floor. -/
theorem eleven_anchor_five_six_residue_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73)
    (hz : (residue (G := G) I).card = 5)
    (he : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 6) : False := by
  obtain ⟨hPositive, hProfile⟩ := FiveSix.groups_of_catalogue hNo14 hI hLocal hSize hcut hz he hG
  let c : FiveSix.Context G I := ⟨hG, hNo14, hI, hLocal, hSize, hPositive⟩
  obtain ⟨i, hi, f, hAdj⟩ := eleven_anchor_residue_atlas_five hG hNo14 hI hLocal hSize hcut hz
  let B := G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))
  let A := FiveSix.shape i
  let iso : B ≃g A := ⟨Equiv.refl _, by intro x y; exact (hAdj x y).symm⟩
  have hB : B.edgeFinset.card = 6 := by rw [eleven_anchor_labeled_residue_edges f]; exact he
  have hA : A.edgeFinset.card = 6 := iso.card_edgeFinset_eq.symm.trans hB
  rcases FiveSix.shape_cases i hi hA with rfl | rfl | rfl
  · exact FiveSix.label_five c ⟨f, hAdj⟩ hProfile hz he
  · exact FiveSix.label_eight c ⟨f, hAdj⟩ hProfile
  · exact FiveSix.label_ten c ⟨f, hAdj⟩ hProfile

#print axioms eleven_anchor_five_six_residue_impossible

end Erdos151.Order67
