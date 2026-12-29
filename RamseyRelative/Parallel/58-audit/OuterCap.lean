import OuterBase
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
The unedited rank bound for every old trace with at most two units of slack.
The proof counts all class omissions first. This excludes private points at
inactive homes even when several layers share one home.
-/

namespace Price58

open Finset

variable {V U : Type} [DecidableEq V] [Fintype V] [DecidableEq U] {h C : ℕ}
  {D : Design V h}

namespace Grouped

variable (P : Grouped D U C)

theorem indices_free {s : Finset U} (hs : P.H.Free s) :
    ∀ i ∈ P.indices s, Disjoint (D.N i) (P.indices s) := by
  intro i hi
  obtain ⟨u, hu, hu'⟩ := P.mem_indices.mp hi
  apply disjoint_left.mpr
  intro j hji hj
  obtain ⟨v, hv, hv'⟩ := P.mem_indices.mp hj
  exact hs u hu v hv (P.cls_edges _ _ hji _ hu' _ hv')

omit [Fintype V] in
theorem blocks_bound (t : Finset V) : (t.biUnion P.cls).card ≤ t.card * P.m := by
  rw [P.blocks_card, ← sum_const_nat (s := t) (m := P.m)
    (f := fun _ => P.m) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = D.zero
  · subst i
    have := P.zero_size
    omega
  · have := P.cls_size _ hi
    omega

end Grouped

namespace Design

omit [Fintype V] in
theorem loopless (D : Design V h) (q : V) : q ∉ D.N q := by
  intro eq
  by_cases hq : q ∈ D.S
  · have a := D.star D.zero D.not_zero
    rw [D.origin] at a
    exact disjoint_left.mp (D.independent D.S (.inl a) q hq) eq hq
  · exact disjoint_left.mp (D.independent (D.N q) (.inl (D.star _ hq)) q eq) eq eq

omit [Fintype V] in
theorem maximal_support (rank : Ranked D) {t : Finset V} (ht : t.card = D.S.card)
    (free : ∀ i ∈ t, Disjoint (D.N i) t) {q : V} (hq : q ∉ t) :
    ∃ j ∈ t, q ∈ D.N j := by
  by_contra missing
  have larger : ∀ i ∈ insert q t, Disjoint (D.N i) (insert q t) := by
    intro i hi
    apply disjoint_left.mpr
    intro j hji hj
    rcases mem_insert.mp hi with rfl | hi₁ <;> rcases mem_insert.mp hj with rfl | hj₁
    · exact D.loopless _ hji
    · exact missing ⟨j, hj₁, (D.symmetric _ _).mp hji⟩
    · exact missing ⟨i, hi₁, hji⟩
    · exact disjoint_left.mp (free i hi₁) hji hj₁
  have bound := (rank _ larger).1
  rw [card_insert_of_notMem hq, ht] at bound
  omega

end Design

namespace Outer

variable {P : Grouped D U C}

private theorem with_omissions {s b e : Finset U} (sub : s ⊆ b ∪ e) :
    s.card + (b \ s).card ≤ b.card + e.card := by
  rw [add_comm, card_sdiff_add_card]
  exact (card_le_card (union_subset subset_union_left sub)).trans (card_union_le ..)

theorem misses_extra (o : Outer P) {s : Finset U} {x : U} (hx : x ∈ s)
    (out : x ∉ (P.indices s).biUnion P.cls) : x ∈ o.extra := by
  apply o.cover
  intro j hj
  exact out (mem_biUnion.mpr ⟨j, P.mem_indices.mpr ⟨x, hx, hj⟩, hj⟩)

theorem coarse_with_omissions (o : Outer P) (s : Finset U) :
    s.card + ((P.indices s).biUnion P.cls \ s).card ≤
      (P.indices s).card * P.m + o.extra.card := by
  have sub : s ⊆ (P.indices s).biUnion P.cls ∪ o.extra := by
    intro x hx
    exact mem_union.mpr (or_iff_not_imp_left.mpr (o.misses_extra hx))
  exact (with_omissions sub).trans (Nat.add_le_add_right (P.blocks_bound _) _)

theorem coarse (o : Outer P) (s : Finset U) :
    s.card ≤ (P.indices s).card * P.m + o.extra.card :=
  (Nat.le_add_right ..).trans (o.coarse_with_omissions s)

theorem large_trace (o : Outer P) (rank : Ranked D)
    {s : Finset U} (hs : P.H.Free s) (big : C ≤ s.card + 2) :
    (P.indices s).card = D.S.card ∧
    ((P.indices s).biUnion P.cls \ s).card ≤ o.extra.card + 2 := by
  have bound := o.coarse_with_omissions s
  have cap := P.capacity
  have eq : (P.indices s).card = D.S.card := by
    apply Nat.le_antisymm (rank _ (P.indices_free hs)).1
    by_contra bad
    have le : (P.indices s).card + 1 ≤ D.S.card := by omega
    have cost := Nat.mul_le_mul_right P.m le
    rw [Nat.add_mul, one_mul] at cost
    have := o.slack
    omega
  rw [eq, ← cap] at bound
  exact ⟨eq, by omega⟩

/-- Repetition excludes every private point over a nonrepresented home. -/
theorem has_home (o : Outer P) (rank : Ranked D) {s : Finset U} (hs : P.H.Free s)
    (big : C ≤ s.card + 2) {i : V} (hi : i ∈ D.S) {y : U} (hy : y ∈ s)
    (lay : y ∈ P.layer i) : D.home i ∈ P.indices s := by
  by_contra out
  obtain ⟨size, miss⟩ := o.large_trace rank hs big
  obtain ⟨j, hj, hij⟩ := Design.maximal_support rank size (P.indices_free hs) out
  obtain ⟨a, ha, many, edges⟩ := o.repeatCover _ hi _ hij _ lay
  have sub : a ⊆ (P.indices s).biUnion P.cls \ s := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j, hj, ha hx⟩, fun xs => hs x xs y hy (edges x hx)⟩
  exact Nat.not_le_of_lt many ((card_le_card sub).trans miss)

/-- In case A the core is covered at least once. An upper bound permits
counting its points again for each represented private layer. -/
theorem trace_a (o : Outer P) (rank : Ranked D) {s : Finset U}
    (hs : P.H.Free s) (big : C ≤ s.card + 2) (a : D.A (P.indices s)) :
    s.card + ((P.indices s).biUnion P.cls \ s).card ≤ C := by
  let L := Grouped.active D (P.indices s)
  let f (i : V) := s ∩ (P.M ∪ P.layer i)
  obtain ⟨i, hi, home⟩ := D.hit _ a
  obtain ⟨x, hx, cx⟩ := P.mem_indices.mp home
  have sub : s ⊆ (P.indices s).biUnion P.cls ∪ L.biUnion f := by
    intro y hy
    apply mem_union.mpr
    apply or_iff_not_imp_left.mpr
    intro out
    apply mem_biUnion.mpr
    rcases mem_union.mp (o.parts (o.misses_extra hy out)) with hw | hl
    · rcases mem_union.mp hw with hm | hw
      · exact ⟨i, mem_filter.mpr ⟨hi, home⟩, mem_inter.mpr ⟨hy, mem_union_left _ hm⟩⟩
      · exact False.elim (hs x hx y hy (P.sees_W _ (D.homes i hi) _ cx _ hw))
    · obtain ⟨j, hj, hly⟩ := mem_biUnion.mp hl
      exact ⟨j, mem_filter.mpr ⟨hj, o.has_home rank hs big hj hy hly⟩,
        mem_inter.mpr ⟨hy, mem_union_right _ hly⟩⟩
  have le : (L.biUnion f).card ≤ L.card * P.k := by
    refine card_biUnion_le.trans ?_
    rw [← sum_const_nat (s := L) (m := P.k) (f := fun _ => P.k) (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro j hj
    exact o.oneCap j (mem_filter.mp hj).1 (f j) (hs.mono inter_subset_left) inter_subset_right
  exact (with_omissions sub).trans ((Nat.add_le_add_left le _).trans_eq (P.a_size a))

/-- In case B all private layers are excluded and W provides the slack. -/
theorem trace_b (o : Outer P) (rank : Ranked D) {s : Finset U}
    (hs : P.H.Free s) (big : C ≤ s.card + 2) (b : D.B (P.indices s)) :
    s.card + ((P.indices s).biUnion P.cls \ s).card + 1 ≤ C := by
  have sub : s ⊆ (P.indices s).biUnion P.cls ∪ (s ∩ (P.M ∪ P.W)) := by
    intro y hy
    apply mem_union.mpr
    apply or_iff_not_imp_left.mpr
    intro out
    rcases mem_union.mp (o.parts (o.misses_extra hy out)) with hw | hl
    · exact mem_inter.mpr ⟨hy, hw⟩
    · obtain ⟨i, hi, hly⟩ := mem_biUnion.mp hl
      exact False.elim (disjoint_left.mp (D.b_disj _ b)
        (o.has_home rank hs big hi hy hly) (D.homes i hi))
  have dis : Disjoint ((P.indices s).biUnion P.cls) P.W := by
    apply disjoint_left.mpr
    intro y hy
    obtain ⟨j, _, hy⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (P.cls_W _) hy
  have size := P.b_size b
  rw [card_union_of_disjoint dis] at size
  have le := o.markerCap (s ∩ (P.M ∪ P.W)) (hs.mono inter_subset_left) inter_subset_right
  exact (Nat.add_le_add_right ((with_omissions sub).trans (Nat.add_le_add_left le _)) 1).trans_eq size

theorem traces (o : Outer P) (rank : Ranked D) : P.TraceBound := by
  intro s hs big
  obtain ⟨size, _⟩ := o.large_trace rank hs big
  rcases (rank _ (P.indices_free hs)).2 size with a | b
  · exact .inl ⟨a, o.trace_a rank hs big a⟩
  · exact .inr ⟨b, o.trace_b rank hs big b⟩

omit [Fintype V] in
theorem zero_large (o : Outer P) : 3 ≤ (P.cls D.zero).card := by
  have sub : P.W ⊆ o.extra := by
    intro x hx
    exact o.cover x (fun j hj => disjoint_left.mp (P.cls_W j) hj hx)
  have := card_le_card sub
  have := o.slack
  have := P.zero_size
  omega

/-- The old triangle-free side attains its cap. A point in the zero
class sees a full independent C-set provided by the prescribed covers. -/
theorem exact_cap (o : Outer P) (rank : Ranked D) (tri : P.H.TriangleFree) :
    P.H.Cap C ∧ ∃ s : Finset U, P.H.Free s ∧ s.card = C := by
  constructor
  · intro s hs
    by_cases big : C ≤ s.card + 2
    · rcases o.traces rank s hs big with ⟨_, le⟩ | ⟨_, le⟩ <;> omega
    · omega
  · have pos : 0 < (P.cls D.zero).card := lt_of_lt_of_le (by decide) o.zero_large
    obtain ⟨u, hu⟩ := card_pos.mp pos
    obtain ⟨s, size, sees⟩ := P.outside_neighbours D.not_zero hu
    exact ⟨s, fun x hx y hy => tri (sees x hx) (sees y hy), size⟩

omit [Fintype V] in
/-- Every private layer contains at least k points by the cover at zero.
Their disjoint union is off the classes. -/
theorem layers_size (o : Outer P) : D.S.card * P.k ≤ o.extra.card := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (P.cls D.zero).card from
    lt_of_lt_of_le (by decide) o.zero_large)
  have mass (i : V) (hi : i ∈ D.S) : P.k ≤ (P.layer i).card := by
    have neigh : D.home i ∈ D.N D.zero := by rw [D.origin]; exact D.homes i hi
    obtain ⟨R, sub, size, _⟩ := P.prescribed D.zero u hu i hi neigh
    exact size ▸ card_le_card sub
  have sub : D.S.biUnion P.layer ⊆ o.extra := by
    intro x hx
    obtain ⟨i, hi, lay⟩ := mem_biUnion.mp hx
    exact o.cover x (fun j hj =>
      disjoint_left.mp (P.cls_apart j i hi) hj (mem_union_right _ lay))
  have apart : (D.S : Set V).PairwiseDisjoint P.layer :=
    fun i hi j hj ne => P.layer_apart i hi j hj ne
  calc
    D.S.card * P.k = ∑ _i ∈ D.S, P.k := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ i ∈ D.S, (P.layer i).card := Finset.sum_le_sum mass
    _ = (D.S.biUnion P.layer).card := (card_biUnion apart).symm
    _ ≤ _ := card_le_card sub

omit [Fintype V] in
theorem class_large (o : Outer P) (j : V) : 3 ≤ (P.cls j).card := by
  by_cases hj : j = D.zero
  · exact hj.symm ▸ o.zero_large
  have sub := card_le_card (filter_subset (fun i => D.home i = j) D.S)
  have := (Nat.mul_le_mul_right P.k sub).trans o.layers_size
  have := o.slack
  have := P.cls_size j hj
  omega

omit [Fintype V] in
/-- Three fresh representatives per class, including classes without a layer. -/
theorem selectors3 (o : Outer P) :
    ∃ p q r : V → U, (∀ i, p i ∈ P.cls i) ∧ (∀ i, q i ∈ P.cls i) ∧
      (∀ i, r i ∈ P.cls i) ∧ (∀ i, p i ≠ q i) ∧ (∀ i, p i ≠ r i) ∧ (∀ i, q i ≠ r i) := by
  have fresh (i : V) :
      ∃ x y z : U, x ∈ P.cls i ∧ y ∈ P.cls i ∧ z ∈ P.cls i ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    have many := o.class_large i
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (P.cls i).card by omega)
    have more : 1 < ((P.cls i).erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨y, hy, z, hz, ne⟩ := one_lt_card.mp more
    exact ⟨x, y, z, hx, (mem_erase.mp hy).2, (mem_erase.mp hz).2,
      (mem_erase.mp hy).1.symm, (mem_erase.mp hz).1.symm, ne⟩
  choose p q r hp hq hr pq pr qr using fresh
  exact ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩

end Outer

/-- The W-cap input follows from a matching saturating the core. -/
theorem Graph.marker_bound (H : Graph U) {M W : Finset U} (f : U → U)
    (matched : ∀ x ∈ M, f x ∈ W ∧ H.adj x (f x)) (inj : Set.InjOn f M) :
    ∀ s : Finset U, H.Free s → s ⊆ M ∪ W → s.card ≤ W.card := by
  intro s free sub
  have small : (s \ W).card ≤ (W \ s).card := by
    have core : s \ W ⊆ M := fun _ hx =>
      (mem_union.mp (sub (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
    apply card_le_card_of_injOn f _ (inj.mono core)
    intro x hx
    obtain ⟨hw, e⟩ := matched x (core hx)
    exact mem_sdiff.mpr ⟨hw, fun h => free x (mem_sdiff.mp hx).1 _ h e⟩
  have eq := card_sdiff_add_card W s
  rw [union_comm, ← card_sdiff_add_card] at eq
  omega

end Price58
