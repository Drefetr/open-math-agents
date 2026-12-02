import Order67Reduction
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! High bare-degree counts used in the order-67 case analysis. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open scoped BigOperators Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- At most three vertices cannot all have two ambient bare neighbors in the set. -/
theorem exists_lt_two_bare_neighbors_of_card_le_three {R : Finset (Fin n)}
    (hR : R.Nonempty) (hcard : R.card ≤ 3) :
    ∃ v ∈ R, (R.filter (Bare G v)).card < 2 := by
  classical
  by_contra! hmin
  obtain ⟨v, hv⟩ := hR
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (hmin v hv)
  have hxv : x ≠ v := (mem_filter.mp hx).2.1.ne.symm
  have hyv : y ≠ v := (mem_filter.mp hy).2.1.ne.symm
  have hsubset : ({v, x, y} : Finset (Fin n)) ⊆ R := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv
    · exact (mem_filter.mp hx).1
    · exact (mem_filter.mp hy).1
  have hshape : ({v, x, y} : Finset (Fin n)) = R :=
    eq_of_subset_of_card_le hsubset (by simpa [hxv.symm, hyv.symm, hxy] using hcard)
  have hnot : ¬ Bare G x y := fun hb =>
    hb.2 ⟨v, (mem_filter.mp hx).2.1, (mem_filter.mp hy).2.1⟩
  have hsmall : R.filter (Bare G x) ⊆ {v} := by
    intro z hz
    obtain ⟨hzR, hb⟩ := mem_filter.mp hz
    rw [← hshape] at hzR
    simp only [mem_insert, mem_singleton] at hzR
    rcases hzR with rfl | rfl | rfl
    · exact mem_singleton_self _
    · exact (G.irrefl hb.1).elim
    · exact (hnot hb).elim
  have hle := card_le_card hsmall
  have hge := hmin x (mem_filter.mp hx).1
  simp only [card_singleton] at hle
  omega

/-- The high-vertex part of the one-isolate successor argument. Each four-spoke high
has a successor with two two-spoke highs and three four-spoke highs. The hub sends all
four contacts to its successor and every other omitted high sends exactly two. -/
theorem no_four_spoke_highs_with_successors {A P : Finset (Fin n)}
    (hdisj : Disjoint A P)
    (hA : ∀ a ∈ A, ((A ∪ P).filter (Bare G a)).card ≤ 2)
    (hP : ∀ p ∈ P, ((A ∪ P).filter (Bare G p)).card = 4)
    (hnext : ∀ p ∈ P, ∃ S : Finset (Fin n), S ⊆ A ∪ P ∧
      (S ∩ A).card = 2 ∧ (S ∩ P).card = 3 ∧ p ∉ S ∧
      (∀ x ∈ S, ∀ y ∈ S, ¬ Bare G x y) ∧
      (∀ q ∈ A ∪ P, Bare G p q → q ∈ S) ∧
      (∀ q ∈ A ∪ P, q ∉ S → q ≠ p → (S.filter (Bare G q)).card = 2)) :
    P = ∅ := by
  have hsymm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩
  have hsplit (q : Fin n) :
      ((A ∪ P).filter (Bare G q)).card =
        (A.filter (Bare G q)).card + (P.filter (Bare G q)).card := by
    rw [filter_union, card_union_of_disjoint]
    exact hdisj.mono (filter_subset _ _) (filter_subset _ _)
  have hspokes : ∀ q ∈ P, (∃ a ∈ A, Bare G q a) ∧ 2 ≤ (P.filter (Bare G q)).card := by
    intro q hq
    obtain ⟨T, _, hTA, hTP, _, _, hkeep, _⟩ := hnext q hq
    have hAle : (A.filter (Bare G q)).card ≤ 2 := by
      rw [← hTA]
      apply card_le_card
      intro a ha
      exact mem_inter.mpr ⟨hkeep a (mem_union_left P (mem_filter.mp ha).1)
        (mem_filter.mp ha).2, (mem_filter.mp ha).1⟩
    have hPle : (P.filter (Bare G q)).card ≤ 3 := by
      rw [← hTP]
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨hkeep x (mem_union_right A (mem_filter.mp hx).1)
        (mem_filter.mp hx).2, (mem_filter.mp hx).1⟩
    have hsum := hP q hq
    rw [hsplit] at hsum
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (A.filter (Bare G q)).card by omega)
    exact ⟨⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩, by omega⟩
  by_contra hnonempty
  obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hnonempty
  obtain ⟨S, hS, hSA, hSP, hpS, hind, hkeep, hcross⟩ := hnext p hp
  have hAkeep (a : Fin n) (ha : a ∈ A) (haS : a ∉ S) :
      ∀ q ∈ A ∪ P, Bare G a q → q ∈ S := by
    have hap : a ≠ p := fun h => (Finset.disjoint_left.mp hdisj ha) (h ▸ hp)
    have htwo := hcross a (mem_union_left P ha) haS hap
    have hsub : S.filter (Bare G a) ⊆ (A ∪ P).filter (Bare G a) :=
      filter_subset_filter _ hS
    have hsame := eq_of_subset_of_card_le hsub (by rw [htwo]; exact hA a ha)
    intro q hq hb
    have hmem : q ∈ (A ∪ P).filter (Bare G a) := mem_filter.mpr ⟨hq, hb⟩
    rw [← hsame] at hmem
    exact (mem_filter.mp hmem).1
  let O := P \ S
  let D := O.erase p
  have hOsub : O ⊆ (S ∩ A).biUnion (fun a => (A ∪ P).filter (Bare G a)) := by
    intro q hq
    obtain ⟨hqP, hqS⟩ := mem_sdiff.mp hq
    obtain ⟨a, ha, hqa⟩ := (hspokes q hqP).1
    have hbase := mem_union_right A hqP
    have haS : a ∈ S := by
      by_contra hamiss
      exact hqS (hAkeep a ha hamiss q hbase (hsymm hqa))
    exact mem_biUnion.mpr ⟨a, mem_inter.mpr ⟨haS, ha⟩, mem_filter.mpr ⟨hbase, hsymm hqa⟩⟩
  have hOcard : O.card ≤ 4 := calc
    O.card ≤ ((S ∩ A).biUnion (fun a => (A ∪ P).filter (Bare G a))).card :=
      card_le_card hOsub
    _ ≤ ∑ a ∈ S ∩ A, ((A ∪ P).filter (Bare G a)).card := card_biUnion_le
    _ ≤ ∑ _a ∈ S ∩ A, 2 := sum_le_sum fun a ha => hA a (mem_inter.mp ha).2
    _ = 4 := by simp [hSA]
  have hpO : p ∈ O := mem_sdiff.mpr ⟨hp, hpS⟩
  have hDcard : D.card = O.card - 1 := card_erase_of_mem hpO
  have hD : D.Nonempty := by
    obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (S ∩ P).card by omega)
    obtain ⟨hqS, hqP⟩ := mem_inter.mp hq
    have hsub : P.filter (Bare G q) ⊆ O := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1, fun hxS => hind q hqS x hxS (mem_filter.mp hx).2⟩
    have hle := card_le_card hsub
    have htwo := (hspokes q hqP).2
    exact card_pos.mp (by omega)
  obtain ⟨q, hq, hsmall⟩ := exists_lt_two_bare_neighbors_of_card_le_three
    (G := G) hD (by omega)
  obtain ⟨hqp, hqO⟩ := mem_erase.mp hq
  obtain ⟨hqP, hqS⟩ := mem_sdiff.mp hqO
  have hbase := mem_union_right A hqP
  let U := ((A ∪ P).filter (Bare G q)) \ (S.filter (Bare G q))
  have hUcard : U.card = 2 := by
    dsimp [U]
    rw [card_sdiff_of_subset (filter_subset_filter _ hS), hP q hqP, hcross q hbase hqS hqp]
  have hsub : U ⊆ D.filter (Bare G q) := by
    intro x hx
    obtain ⟨hxR, hb⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    have hxS : x ∉ S := fun hm => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hm, hb⟩)
    have hxp : x ≠ p := fun he => hqS (hkeep q hbase (hsymm (he ▸ hb)))
    have hxP : x ∈ P := (mem_union.mp hxR).resolve_left fun hxA =>
      hqS (hAkeep x hxA hxS q hbase (hsymm hb))
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxp, mem_sdiff.mpr ⟨hxP, hxS⟩⟩, hb⟩
  have hle := card_le_card hsub
  omega

/-- In a two-regular bare graph, an independent subset has at most half the vertices. -/
theorem twice_card_le_of_independent_in_bare_two_regular {U S : Finset (Fin n)}
    (hSubset : S ⊆ U)
    (hIndependent : ∀ v ∈ S, ∀ w ∈ S, ¬ Bare G v w)
    (hDegree : ∀ v ∈ U, (U.filter (Bare G v)).card = 2) :
    2 * S.card ≤ U.card := by
  classical
  have bareSymm {v w : Fin n} (h : Bare G v w) : Bare G w v :=
    ⟨h.1.symm, fun ⟨x, hxw, hxv⟩ => h.2 ⟨x, hxv, hxw⟩⟩
  have fromChosen (v : Fin n) (hv : v ∈ S) : ((U \ S).filter (Bare G v)).card = 2 := by
    rw [← hDegree v (hSubset hv)]
    congr 1
    ext w
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun ⟨⟨hw, _⟩, hBare⟩ => ⟨hw, hBare⟩,
      fun ⟨hw, hBare⟩ => ⟨⟨hw, fun hwS => hIndependent v hv w hwS hBare⟩, hBare⟩⟩
  have sumChosen : (∑ v ∈ S, ((U \ S).filter (Bare G v)).card) = 2 * S.card := by
    calc
      _ = ∑ _ ∈ S, (2 : ℕ) := sum_congr rfl fromChosen
      _ = _ := by simp [Nat.mul_comm]
  have sumCrossings : (∑ v ∈ S, ((U \ S).filter (Bare G v)).card) =
      ∑ w ∈ U \ S, (S.filter (Bare G w)).card := by
    calc
      _ = ∑ v ∈ S, ∑ w ∈ U \ S, if Bare G v w then (1 : ℕ) else 0 := by simp
      _ = ∑ w ∈ U \ S, ∑ v ∈ S, if Bare G v w then (1 : ℕ) else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro w _
        calc
          _ = ∑ v ∈ S, if Bare G w v then (1 : ℕ) else 0 := by
            apply sum_congr rfl
            intro v _
            rw [show Bare G v w ↔ Bare G w v from ⟨bareSymm, bareSymm⟩]
          _ = _ := by simp
  have sumOmitted : (∑ w ∈ U \ S, (S.filter (Bare G w)).card) ≤ 2 * (U \ S).card := by
    calc
      _ ≤ ∑ _ ∈ U \ S, (2 : ℕ) := by
        apply sum_le_sum
        intro w hw
        rw [← hDegree w (mem_sdiff.mp hw).1]
        exact card_le_card (filter_subset_filter _ hSubset)
      _ = _ := by simp [Nat.mul_comm]
  have hCard := card_sdiff_add_card_eq_card hSubset
  omega

/-- Crossing degree sums agree for two independent supports, even if they overlap. -/
theorem sum_crossing_degrees_eq_of_independent {V : Type*} (H : SimpleGraph V)
    (S T : Finset V) (hS : ∀ v ∈ S, ∀ w ∈ S, ¬ H.Adj v w)
    (hT : ∀ v ∈ T, ∀ w ∈ T, ¬ H.Adj v w) :
    (∑ v ∈ S \ T, (T.filter (H.Adj v)).card) =
      ∑ w ∈ T \ S, (S.filter (H.Adj w)).card := by
  classical
  have restrict {A B : Finset V} {v : V} (hv : v ∈ B)
      (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) :
      A.filter (H.Adj v) = (A \ B).filter (H.Adj v) := by
    ext w
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun ⟨hw, ha⟩ => ⟨⟨hw, fun hwB => hB v hv w hwB ha⟩, ha⟩,
      fun ⟨⟨hw, _⟩, ha⟩ => ⟨hw, ha⟩⟩
  calc
    _ = ∑ v ∈ S \ T, ((T \ S).filter (H.Adj v)).card :=
      sum_congr rfl fun _ hv => congrArg Finset.card (restrict (A := T) (mem_sdiff.mp hv).1 hS)
    _ = ∑ v ∈ S \ T, ∑ w ∈ T \ S, if H.Adj v w then (1 : ℕ) else 0 := by simp
    _ = ∑ w ∈ T \ S, ∑ v ∈ S \ T, if H.Adj v w then (1 : ℕ) else 0 := sum_comm
    _ = ∑ w ∈ T \ S, ∑ v ∈ S \ T, if H.Adj w v then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro v _
      rw [H.adj_comm v w]
    _ = ∑ w ∈ T \ S, ((S \ T).filter (H.Adj w)).card := by simp
    _ = _ := sum_congr rfl fun _ hw =>
      congrArg Finset.card (restrict (A := S) (mem_sdiff.mp hw).1 hT).symm

/-- A strict crossing deficit among degrees at most two on one side of equal-sized
independent supports forces a crossing deficit on the other side. -/
theorem exists_crossing_degree_defect_of_equal_card {V : Type*} (H : SimpleGraph V)
    (S T : Finset V) (hS : ∀ v ∈ S, ∀ w ∈ S, ¬ H.Adj v w)
    (hT : ∀ v ∈ T, ∀ w ∈ T, ¬ H.Adj v w) (hCard : S.card = T.card)
    (hSdeg : ∀ v ∈ S \ T, (T.filter (H.Adj v)).card ≤ 2)
    (hDefect : ∃ v ∈ S \ T, (T.filter (H.Adj v)).card < 2) :
    ∃ w ∈ T \ S, (S.filter (H.Adj w)).card < 2 := by
  classical
  by_contra! hTdeg
  have hST := card_sdiff_add_card_inter S T
  have hTS := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at hTS
  have hdiff : (S \ T).card = (T \ S).card := by omega
  have hs : (∑ v ∈ S \ T, (T.filter (H.Adj v)).card) < 2 * (S \ T).card := by
    have hlt : (∑ v ∈ S \ T, (T.filter (H.Adj v)).card) <
        ∑ _v ∈ S \ T, (2 : ℕ) := sum_lt_sum hSdeg hDefect
    simpa [Nat.mul_comm] using hlt
  have ht : 2 * (T \ S).card ≤ ∑ w ∈ T \ S, (S.filter (H.Adj w)).card := by
    have hle : (∑ _w ∈ T \ S, (2 : ℕ)) ≤
        ∑ w ∈ T \ S, (S.filter (H.Adj w)).card := sum_le_sum hTdeg
    simpa [Nat.mul_comm] using hle
  rw [sum_crossing_degrees_eq_of_independent H S T hS hT, hdiff] at hs
  exact (not_lt_of_ge ht) hs

/-- Equal-sized independent supports cannot have a strict crossing degree defect on
one side when that side has degrees at most two and the other has degrees exactly two. -/
theorem no_crossing_degree_defect_of_equal_card {V : Type*} (H : SimpleGraph V)
    (S T : Finset V) (hS : ∀ v ∈ S, ∀ w ∈ S, ¬ H.Adj v w)
    (hT : ∀ v ∈ T, ∀ w ∈ T, ¬ H.Adj v w) (hCard : S.card = T.card)
    (hSdeg : ∀ v ∈ S \ T, (T.filter (H.Adj v)).card ≤ 2)
    (hDefect : ∃ v ∈ S \ T, (T.filter (H.Adj v)).card < 2)
    (hTdeg : ∀ w ∈ T \ S, (S.filter (H.Adj w)).card = 2) : False := by
  classical
  obtain ⟨w, hw, hlt⟩ :=
    exists_crossing_degree_defect_of_equal_card H S T hS hT hCard hSdeg hDefect
  rw [hTdeg w hw] at hlt
  exact lt_irrefl _ hlt

/-- Adjacent vertices cannot share an ambient bare neighbor. -/
theorem disjoint_bare_neighbor_filters_of_adj {U : Finset (Fin n)} {v w : Fin n}
    (hAdj : G.Adj v w) : Disjoint (U.filter (Bare G v)) (U.filter (Bare G w)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hv hw
  exact (mem_filter.mp hv).2.2 ⟨w, hAdj.symm, (mem_filter.mp hw).2.1⟩

/-- Five successive adjacent holders cannot each use half of the same nonempty
bare-neighbor support. Consecutive supports must be complements. -/
theorem no_five_cycle_with_equal_half_bare_supports
    {U : Finset (Fin n)} {k : ℕ} {a b c d e : Fin n}
    (hk : 0 < k) (hU : U.card = 2 * k)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a)
    (ha : (U.filter (Bare G a)).card = k)
    (hb : (U.filter (Bare G b)).card = k)
    (hc : (U.filter (Bare G c)).card = k)
    (hd : (U.filter (Bare G d)).card = k)
    (he : (U.filter (Bare G e)).card = k) : False := by
  classical
  have compl {v w : Fin n} (h : G.Adj v w)
      (hv : (U.filter (Bare G v)).card = k)
      (hw : (U.filter (Bare G w)).card = k) :
      U.filter (Bare G w) = U \ U.filter (Bare G v) := by
    have hDisjoint := disjoint_bare_neighbor_filters_of_adj (U := U) h
    apply eq_of_subset_of_card_le
    · intro z hz
      exact mem_sdiff.mpr ⟨(mem_filter.mp hz).1,
        fun hzV => Finset.disjoint_left.mp hDisjoint hzV hz⟩
    · rw [card_sdiff_of_subset (filter_subset _ _), hv, hU, hw]
      omega
  have hac : U.filter (Bare G a) = U.filter (Bare G c) :=
    (compl hab.symm hb ha).trans (compl hbc hb hc).symm
  have hce : U.filter (Bare G c) = U.filter (Bare G e) :=
    (compl hcd.symm hd hc).trans (compl hde hd he).symm
  have hDisjoint := disjoint_bare_neighbor_filters_of_adj (U := U) hea
  rw [← hac.trans hce] at hDisjoint
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (U.filter (Bare G a)).card by omega)
  exact Finset.disjoint_left.mp hDisjoint hz hz

section TwoEdgePaths

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (F : SimpleGraph V) [DecidableRel F.Adj]

/-- If neighbors are independent and distinct vertices have at most two common neighbors,
a vertex of degree `d` in a graph of minimum degree three needs at least `2*d+1` vertices. -/
theorem order_ge_twice_degree_add_one_of_common_neighbors_le_two (v : V)
    (hMin : ∀ x, 3 ≤ F.degree x)
    (hTriangle : ∀ ⦃x y z⦄, F.Adj x y → F.Adj x z → ¬ F.Adj y z)
    (hCommon : ∀ ⦃x y⦄, x ≠ y → (F.neighborFinset x ∩ F.neighborFinset y).card ≤ 2) :
    2 * F.degree v + 1 ≤ Fintype.card V := by
  classical
  let N := F.neighborFinset v
  let W := univ \ insert v N
  have hTwoFrom (x : V) (hx : x ∈ N) : 2 ≤ (W.bipartiteAbove F.Adj x).card := by
    have hvx : F.Adj v x := by simpa [N] using hx
    have hNeighbors : W.bipartiteAbove F.Adj x = (F.neighborFinset x).erase v := by
      ext y
      simp only [mem_bipartiteAbove, W, N, mem_sdiff, mem_univ, true_and,
        mem_insert, mem_erase, mem_neighborFinset]
      exact ⟨fun ⟨hout, hxy⟩ => ⟨fun hy => hout (Or.inl hy), hxy⟩,
        fun ⟨hy, hxy⟩ => ⟨fun hin => hin.elim hy (fun hvy => hTriangle hvx hvy hxy), hxy⟩⟩
    have hvNeighbor : v ∈ F.neighborFinset x := by simpa using hvx.symm
    rw [hNeighbors, card_erase_of_mem hvNeighbor, card_neighborFinset_eq_degree]
    have := hMin x
    omega
  have hTwoTo (y : V) (hy : y ∈ W) : (N.bipartiteBelow F.Adj y).card ≤ 2 := by
    have hne : v ≠ y := fun hvy => (mem_sdiff.mp hy).2 (mem_insert.mpr (Or.inl hvy.symm))
    refine (card_le_card ?_).trans (hCommon hne)
    intro x hx
    have hxAdj : x ∈ N ∧ F.Adj x y := by simpa only [mem_bipartiteBelow] using hx
    exact mem_inter.mpr ⟨hxAdj.1, by simpa using hxAdj.2.symm⟩
  have hCut : 2 * N.card ≤ 2 * W.card := by
    calc
      _ = ∑ x ∈ N, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ N, (W.bipartiteAbove F.Adj x).card := sum_le_sum hTwoFrom
      _ = ∑ y ∈ W, (N.bipartiteBelow F.Adj y).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow F.Adj
      _ ≤ ∑ y ∈ W, (2 : ℕ) := sum_le_sum hTwoTo
      _ = _ := by simp [Nat.mul_comm]
  have hvN : v ∉ N := by simp [N]
  have hCard := card_sdiff_add_card_eq_card (subset_univ (insert v N))
  rw [card_insert_of_notMem hvN, card_univ] at hCard
  change W.card + (N.card + 1) = Fintype.card V at hCard
  have hDegree : N.card = F.degree v := card_neighborFinset_eq_degree F v
  omega

/-- The codegree and order bounds used in the six-spoke degree-eleven exclusion are incompatible. -/
theorem no_small_graph_with_min_degree_three_and_common_neighbors_le_two (v : V)
    (hMin : ∀ x, 3 ≤ F.degree x)
    (hTriangle : ∀ ⦃x y z⦄, F.Adj x y → F.Adj x z → ¬ F.Adj y z)
    (hCommon : ∀ ⦃x y⦄, x ≠ y → (F.neighborFinset x ∩ F.neighborFinset y).card ≤ 2)
    (hOrder : Fintype.card V ≤ 8)
    (hDegreeThree : (∃ x, F.degree x = 3) → Fintype.card V ≤ 7) : False := by
  classical
  have hLower (x : V) := order_ge_twice_degree_add_one_of_common_neighbors_le_two
    F x hMin hTriangle hCommon
  have hAll (x : V) : F.degree x = 3 := by
    have := hMin x
    have := hLower x
    omega
  have hSeven : Fintype.card V = 7 := by
    have := hDegreeThree ⟨v, hAll v⟩
    have := hLower v
    have := hAll v
    omega
  have hTotal : (∑ x, F.degree x) = 21 := by simp [hAll, hSeven]
  have hEven := F.sum_degrees_eq_twice_card_edges
  omega

end TwoEdgePaths

/-- The five high anchors in a six-spoke degree-eleven probe saturate both degree sums. -/
theorem eleven_six_spoke_terminal_profile (b c : Fin 5 → ℕ)
    (hB : ∀ i, b i ≤ 11) (hC : ∀ i, c i ≤ 8)
    (hEleven : ∀ i, b i = 11 → c i ≤ 6) (hEight : ∀ i, c i = 8 → b i ≤ 9)
    (hBareSum : 53 ≤ ∑ i, b i) (hLowSum : 32 ≤ ∑ i, c i) :
    (∑ i, b i) = 53 ∧ (∑ i, c i) = 32 ∧
      (∀ i, b i + c i = 17) ∧ 3 ≤ (univ.filter fun i => b i = 11).card ∧
        (univ.filter fun i => b i = 11).card ≤ 4 := by
  classical
  have hPoint (i : Fin 5) : b i + c i ≤ 17 := by
    have hb := hB i
    have hc := hC i
    by_cases hbi : b i = 11
    · have := hEleven i hbi
      omega
    · by_cases hci : c i = 8
      · have := hEight i hci
        omega
      · omega
  have hCapacity : (∑ _i : Fin 5, (17 : ℕ)) = 85 := by decide
  have hBoth := sum_le_sum (s := univ) (fun i _ => hPoint i)
  rw [hCapacity, sum_add_distrib] at hBoth
  have hExact (i : Fin 5) : b i + c i = 17 := by
    apply le_antisymm (hPoint i)
    by_contra! hi
    have hStrict := sum_lt_sum (s := univ) (fun j _ => hPoint j) ⟨i, mem_univ _, hi⟩
    rw [hCapacity, sum_add_distrib] at hStrict
    omega
  let eleven := (univ : Finset (Fin 5)).filter fun i => b i = 11
  let isEleven (i : Fin 5) : ℕ := if b i = 11 then 1 else 0
  have hIndicator : (∑ i, isEleven i) = eleven.card := by
    unfold isEleven eleven
    rw [← sum_filter]
    simp
  have hAtMost (i : Fin 5) : b i ≤ 10 + isEleven i := by
    have hb := hB i
    unfold isEleven
    split <;> omega
  have hAtLeast (i : Fin 5) : 9 + 2 * isEleven i ≤ b i := by
    have hc := hC i
    have hi := hExact i
    unfold isEleven
    split <;> omega
  have hUpper := sum_le_sum (s := univ) (fun i _ => hAtMost i)
  rw [sum_add_distrib, hIndicator] at hUpper
  have hLower := sum_le_sum (s := univ) (fun i _ => hAtLeast i)
  rw [sum_add_distrib, ← mul_sum, hIndicator] at hLower
  have hConstantTen : (∑ _i : Fin 5, (10 : ℕ)) = 50 := by decide
  have hConstantNine : (∑ _i : Fin 5, (9 : ℕ)) = 45 := by decide
  rw [hConstantTen] at hUpper
  rw [hConstantNine] at hLower
  change _ ∧ _ ∧ _ ∧ 3 ≤ eleven.card ∧ eleven.card ≤ 4
  exact ⟨by omega, by omega, hExact, by omega, by omega⟩

/-- The six high anchors in a local twelve-set at a six-spoke degree-twelve
mark attain the bare-degree envelope at every anchor. -/
theorem twelve_six_spoke_local_support (b c : Fin 6 → ℕ)
    (hB : ∀ i, b i ≤ 12) (hC : ∀ i, c i ≤ 8)
    (hEnvelope : ∀ i, b i + c i ≤ 18)
    (hBareSum : 64 ≤ ∑ i, b i) (hLowSum : 44 ≤ ∑ i, c i) :
    (∑ i, b i) = 64 ∧ (∑ i, c i) = 44 ∧
      ∀ i, (b i = 10 ∧ c i = 8) ∨ (b i = 11 ∧ c i = 7) ∨ (b i = 12 ∧ c i = 6) := by
  classical
  have hCapacity : (∑ _i : Fin 6, (18 : ℕ)) = 108 := by decide
  have hBoth := sum_le_sum (s := univ) (fun i _ => hEnvelope i)
  rw [hCapacity, sum_add_distrib] at hBoth
  refine ⟨by omega, by omega, fun i => ?_⟩
  have hExact : b i + c i = 18 := by
    apply le_antisymm (hEnvelope i)
    by_contra! hi
    have hStrict := sum_lt_sum (s := univ) (fun j _ => hEnvelope j)
      ⟨i, mem_univ _, hi⟩
    rw [hCapacity, sum_add_distrib] at hStrict
    omega
  have hb := hB i
  have hc := hC i
  omega

/-- A row of six highs near a degree-eleven pair bounds the number of cross edges.
The row degrees exclude the distinguished spouse edge of each high. -/
theorem eleven_pair_cross_sum_le (d c : Fin 6 → ℕ) (otherPositive : ℕ)
    (hOther : otherPositive ≤ 6)
    (hC : ∀ i, c i ≤ 8)
    (hB : ∀ i, 1 + d i + c i ≤ 10)
    (hLow : 46 ≤ (∑ i, c i) + otherPositive) :
    (∑ i, d i) ≤ 2 + (univ.filter fun i => 0 < d i).card + otherPositive ∧
      (∑ i, d i) ≤ 14 := by
  classical
  let positive := (univ : Finset (Fin 6)).filter fun i => 0 < d i
  let indicator (i : Fin 6) : ℕ := if 0 < d i then 1 else 0
  have hIndicator : (∑ i, indicator i) = positive.card := by
    unfold indicator positive
    rw [← sum_filter]
    simp
  have hPoint (i : Fin 6) : d i + c i ≤ 8 + indicator i := by
    have hb := hB i
    have hc := hC i
    unfold indicator
    split <;> omega
  have hBound := sum_le_sum (s := univ) (fun i _ => hPoint i)
  have hConstant : (∑ _i : Fin 6, (8 : ℕ)) = 48 := by decide
  rw [sum_add_distrib, sum_add_distrib, hConstant, hIndicator] at hBound
  have hPositive : positive.card ≤ 6 := by
    simpa [positive] using card_filter_le (s := (univ : Finset (Fin 6))) (p := fun i => 0 < d i)
  change _ ≤ 2 + positive.card + otherPositive ∧ _
  omega

/-- Repeated use of a vertex in a finite family is counted by ordered intersections. -/
theorem twice_card_sum_le_pool_and_overlaps {ι α : Type*}
    [DecidableEq ι] [DecidableEq α]
    (S : Finset ι) (L : Finset α) (C : ι → Finset α)
    (hPool : ∀ i ∈ S, C i ⊆ L) :
    2 * (∑ i ∈ S, (C i).card) ≤ 2 * L.card +
      ∑ ij ∈ S.offDiag, (C ij.1 ∩ C ij.2).card := by
  classical
  let users (x : α) := S.filter (fun i => x ∈ C i)
  have hCard {F : Finset α} (hF : F ⊆ L) :
      F.card = ∑ x ∈ L, if x ∈ F then (1 : ℕ) else 0 := by
    rw [← sum_filter]
    have hFilter : L.filter (fun x => x ∈ F) = F := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right, fun hx => ⟨hF hx, hx⟩⟩
    rw [hFilter, sum_const]
    simp
  have hTotal : (∑ i ∈ S, (C i).card) = ∑ x ∈ L, (users x).card := calc
    _ = ∑ i ∈ S, ∑ x ∈ L, if x ∈ C i then (1 : ℕ) else 0 :=
      sum_congr rfl (fun i hi => hCard (hPool i hi))
    _ = ∑ x ∈ L, ∑ i ∈ S, if x ∈ C i then (1 : ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      simp [users]
  have hOverlap : (∑ ij ∈ S.offDiag, (C ij.1 ∩ C ij.2).card) =
      ∑ x ∈ L, (users x).offDiag.card := calc
    _ = ∑ ij ∈ S.offDiag, ∑ x ∈ L, if x ∈ C ij.1 ∩ C ij.2 then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro ij hij
      exact hCard (fun _ hx => hPool ij.1 (mem_offDiag.mp hij).1 (mem_inter.mp hx).1)
    _ = ∑ x ∈ L, ∑ ij ∈ S.offDiag, if x ∈ C ij.1 ∩ C ij.2 then (1 : ℕ) else 0 :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      have hFilter :
          S.offDiag.filter (fun ij => x ∈ C ij.1 ∩ C ij.2) = (users x).offDiag := by
        ext ij
        simp [users, mem_offDiag, and_assoc, and_left_comm, and_comm]
      rw [hFilter]
      simp
  rw [hTotal, hOverlap, mul_sum]
  have hCapacity : (∑ _x ∈ L, (2 : ℕ)) = 2 * L.card := by
    simp [Nat.mul_comm]
  rw [← hCapacity, ← sum_add_distrib]
  refine sum_le_sum (fun x _ => ?_)
  let m := (users x).card
  rw [offDiag_card]
  change 2 * m ≤ 2 + (m * m - m)
  rcases le_or_gt m 2 with hm | hm
  · interval_cases m <;> decide
  · have hMul := Nat.mul_le_mul_left m (show 2 ≤ m - 1 by omega)
    rw [Nat.mul_sub_one] at hMul
    omega

/-- The five high anchors of the eleven-set reached from a nine-spoke mark with
eight low neighbors consist of four degree-ten highs and one degree-nine high. -/
theorem five_high_support_of_bare_sum_and_low_sum (b c : Fin 5 → ℕ)
    (hB : ∀ i, b i ≤ 10) (hC : ∀ i, c i ≤ 8)
    (hTen : ∀ i, b i = 10 → c i ≤ 6)
    (hBareSum : 49 ≤ ∑ i, b i) (hLowSum : 32 ≤ ∑ i, c i) :
    ∃ k, b k = 9 ∧ c k = 8 ∧ ∀ i, i ≠ k → b i = 10 ∧ c i = 6 := by
  classical
  have hEnvelope (i : Fin 5) : b i + c i ≤ 17 := by
    by_cases hb : b i = 10
    · have hc := hTen i hb
      omega
    · have := hB i
      have := hC i
      omega
  obtain ⟨k, hk⟩ : ∃ k, b k + c k = 17 := by
    by_contra! hNo
    have hSum := sum_le_sum (s := (univ : Finset (Fin 5))) (fun i _ =>
      show b i + c i ≤ 16 by have := hEnvelope i; have := hNo i; omega)
    have hConst : (∑ _ : Fin 5, (16 : ℕ)) = 80 := by decide
    rw [sum_add_distrib, hConst] at hSum
    omega
  have hb : b k = 9 := by
    have hbk := hB k
    have hck := hC k
    by_cases h : b k = 10
    · have hc := hTen k h
      omega
    · omega
  have hc : c k = 8 := by omega
  have hBPoint (i : Fin 5) : b i ≤ if i = k then 9 else 10 := by
    split <;> rename_i hi
    · simp [hi, hb]
    · exact hB i
  have hBareCap : (∑ i : Fin 5, if i = k then (9 : ℕ) else 10) = 49 := by
    fin_cases k <;> decide
  have hBOther (i : Fin 5) (hi : i ≠ k) : b i = 10 := by
    by_contra h
    have hStrict := sum_lt_sum (s := (univ : Finset (Fin 5))) (fun j _ => hBPoint j)
      ⟨i, mem_univ _, by simp only [if_neg hi]; have := hB i; omega⟩
    rw [hBareCap] at hStrict
    omega
  have hCPoint (i : Fin 5) : c i ≤ if i = k then 8 else 6 := by
    split <;> rename_i hi
    · exact hC i
    · exact hTen i (hBOther i hi)
  have hLowCap : (∑ i : Fin 5, if i = k then (8 : ℕ) else 6) = 32 := by
    fin_cases k <;> decide
  refine ⟨k, hb, hc, fun i hi => ⟨hBOther i hi, ?_⟩⟩
  by_contra h
  have hStrict := sum_lt_sum (s := (univ : Finset (Fin 5))) (fun j _ => hCPoint j)
    ⟨i, mem_univ _, by simp only [if_neg hi]; have := hTen i (hBOther i hi); omega⟩
  rw [hLowCap] at hStrict
  omega

/-- A five-anchor support achieving bare sum fifty leaves no room for a low
sum above thirty when each degree-ten anchor has at most six low neighbors. -/
theorem no_five_high_support_of_bare_sum_fifty (b c : Fin 5 → ℕ)
    (hB : ∀ i, b i ≤ 10) (hTen : ∀ i, b i = 10 → c i ≤ 6)
    (hBareSum : 50 ≤ ∑ i, b i) (hLowSum : 31 ≤ ∑ i, c i) : False := by
  classical
  have hAll (i : Fin 5) : b i = 10 := by
    by_contra hi
    have hStrict := sum_lt_sum (s := (univ : Finset (Fin 5))) (fun j _ => hB j)
      ⟨i, mem_univ _, lt_of_le_of_ne (hB i) hi⟩
    have hFifty : (∑ _ : Fin 5, (10 : ℕ)) = 50 := by decide
    rw [hFifty] at hStrict
    omega
  have hCap := sum_le_sum (s := (univ : Finset (Fin 5))) (fun i _ => hTen i (hAll i))
  have hThirty : (∑ _ : Fin 5, (6 : ℕ)) = 30 := by decide
  rw [hThirty] at hCap
  omega

/-- A retained low that contacts an unmarked high uses an available crossing
shortage there or contributes to the additional excess above two. -/
theorem card_contacting_le_crossing_shortage_add_excess {ι α : Type*}
    [DecidableEq ι] [DecidableEq α]
    (U : Finset ι) (L : Finset α) (contact : α → ι → Prop) (k : ι → ℕ) :
    (L.filter fun x => ∃ i ∈ U, contact x i).card ≤
      (∑ i ∈ U, (2 - k i)) +
        ∑ i ∈ U, ((k i + (L.filter fun x => contact x i).card - 2) - (k i - 2)) := by
  classical
  let r (i : ι) := (L.filter fun x => contact x i).card
  have hContact (x : α) :
      (if ∃ i ∈ U, contact x i then (1 : ℕ) else 0) ≤
        ∑ i ∈ U, if contact x i then (1 : ℕ) else 0 := by
    by_cases hx : ∃ i ∈ U, contact x i
    · rw [if_pos hx]
      obtain ⟨i, hi, hxi⟩ := hx
      have hOne := single_le_sum (f := fun j => if contact x j then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hi
      simpa [hxi] using hOne
    · simp [hx]
  calc
    _ = (∑ x ∈ L, if ∃ i ∈ U, contact x i then (1 : ℕ) else 0) := by
      rw [← sum_filter]
      simp
    _ ≤ ∑ x ∈ L, ∑ i ∈ U, if contact x i then (1 : ℕ) else 0 :=
      sum_le_sum fun x _ => hContact x
    _ = ∑ i ∈ U, r i := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      unfold r
      rw [← sum_filter]
      simp
    _ ≤ _ := by
      change _ ≤ (∑ i ∈ U, (2 - k i)) +
        ∑ i ∈ U, ((k i + r i - 2) - (k i - 2))
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => by omega

/-- A nonempty class with a neighbor at each vertex has at least six vertices
if each vertex omits itself from an independent choice of three or more
class members that includes all its class neighbors. -/
theorem card_ge_six_of_retained_independent_choices {ι : Type*} [DecidableEq ι]
    (H : SimpleGraph ι) (Y : Finset ι) (hY : Y.Nonempty)
    (hneighbors : ∀ v ∈ Y, ∃ w ∈ Y, H.Adj v w)
    (hchoices : ∀ v ∈ Y, ∃ S : Finset ι, S ⊆ Y ∧ v ∉ S ∧ 3 ≤ S.card ∧
      (∀ w ∈ Y, H.Adj v w → w ∈ S) ∧ (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y)) :
    6 ≤ Y.card := by
  classical
  have hdeg (v : ι) (hv : v ∈ Y) : (Y.filter (H.Adj v)).card + 3 ≤ Y.card := by
    obtain ⟨w, hw, hvw⟩ := hneighbors v hv
    obtain ⟨S, hSY, _, hsize, hkeep, hind⟩ := hchoices w hw
    have hvS := hkeep v hv hvw.symm
    have hdisj : Disjoint S (Y.filter (H.Adj v)) := disjoint_left.mpr fun x hx hxN =>
      hind v hvS x hx (mem_filter.mp hxN).2
    have hcap : (S ∪ Y.filter (H.Adj v)).card ≤ Y.card :=
      card_le_card (union_subset hSY (filter_subset _ _))
    rw [card_union_of_disjoint hdisj] at hcap
    omega
  by_contra! hsmall
  obtain ⟨a, ha⟩ := hY
  obtain ⟨b, hb, hab⟩ := hneighbors a ha
  obtain ⟨c, hc, d, hd, hca, hcb, hda, hdb, hcd⟩ :
      ∃ c ∈ Y, ∃ d ∈ Y, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ H.Adj c d := by
    by_contra hnone
    have hsub : Y ⊆ Y.filter (H.Adj a) ∪ Y.filter (H.Adj b) := by
      intro x hx
      by_cases hxa : x = a
      · subst x
        exact mem_union_right _ (mem_filter.mpr ⟨ha, hab.symm⟩)
      by_cases hxb : x = b
      · subst x
        exact mem_union_left _ (mem_filter.mpr ⟨hb, hab⟩)
      obtain ⟨y, hy, hxy⟩ := hneighbors x hx
      by_cases hya : y = a
      · subst y
        exact mem_union_left _ (mem_filter.mpr ⟨hx, hxy.symm⟩)
      by_cases hyb : y = b
      · subst y
        exact mem_union_right _ (mem_filter.mpr ⟨hx, hxy.symm⟩)
      exact (hnone ⟨x, hx, y, hy, hxa, hxb, hya, hyb, hxy⟩).elim
    have hcover := (card_le_card hsub).trans (card_union_le _ _)
    have haDeg := hdeg a ha
    have hbDeg := hdeg b hb
    omega
  let endpoints : Finset ι := {a, b, c, d}
  have hfour : endpoints.card = 4 := by
    simp [endpoints, hab.ne, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd.ne]
  obtain ⟨v, hv, hvOutside⟩ : ∃ v ∈ Y, 5 ≤ Y.card → v ∉ endpoints := by
    by_cases hfive : 5 ≤ Y.card
    · have hnot : ¬ Y ⊆ endpoints := fun h => by
        have hh := card_le_card h
        omega
      obtain ⟨v, hv, hout⟩ := Finset.not_subset.mp hnot
      exact ⟨v, hv, fun _ => hout⟩
    · exact ⟨a, ha, fun h => False.elim (hfive h)⟩
  obtain ⟨S, hSY, hvS, hsize, _, hind⟩ := hchoices v hv
  have misses {s t : ι} (hst : H.Adj s t) : ∃ x, (x = s ∨ x = t) ∧ x ∉ S := by
    by_cases hs : s ∈ S
    · exact ⟨t, Or.inr rfl, fun ht => hind s hs t ht hst⟩
    · exact ⟨s, Or.inl rfl, hs⟩
  obtain ⟨x, hx, hxS⟩ := misses hab
  obtain ⟨y, hy, hyS⟩ := misses hcd
  have hxY : x ∈ Y := by rcases hx with rfl | rfl <;> assumption
  have hyY : y ∈ Y := by rcases hy with rfl | rfl <;> assumption
  have hxEnd : x ∈ endpoints := by rcases hx with rfl | rfl <;> simp [endpoints]
  have hyEnd : y ∈ endpoints := by rcases hy with rfl | rfl <;> simp [endpoints]
  have hxy : x ≠ y := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> symm <;> assumption
  have hxMiss : x ∈ Y \ S := mem_sdiff.mpr ⟨hxY, hxS⟩
  have hyMiss : y ∈ Y \ S := mem_sdiff.mpr ⟨hyY, hyS⟩
  have htwo : 2 ≤ (Y \ S).card := by
    have hsub : ({x, y} : Finset ι) ⊆ Y \ S := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxMiss
      · exact hyMiss
    simpa [hxy] using card_le_card hsub
  have hsplit := card_sdiff_add_card_eq_card hSY
  have hvMiss : v ∈ Y \ S := mem_sdiff.mpr ⟨hv, hvS⟩
  have hvEnd := hvOutside (by omega)
  have hvx : v ≠ x := fun h => hvEnd (h ▸ hxEnd)
  have hvy : v ≠ y := fun h => hvEnd (h ▸ hyEnd)
  have hthree : 3 ≤ (Y \ S).card := by
    have hsub : ({v, x, y} : Finset ι) ⊆ Y \ S := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hvMiss
      · exact hxMiss
      · exact hyMiss
    simpa [hvx, hvy, hxy] using card_le_card hsub
  omega

/-- If every vertex of a four-set can choose an edge between two other
vertices that miss it, the induced graph is a matching of two edges. -/
theorem four_choose_edge_between_nonneighbors {ι : Type*} [DecidableEq ι]
    {H : SimpleGraph ι} {X : Finset ι} (hcard : X.card = 4)
    (hchoose : ∀ x ∈ X, ∃ a ∈ X, ∃ b ∈ X,
      a ≠ x ∧ b ≠ x ∧ H.Adj a b ∧ ¬ H.Adj x a ∧ ¬ H.Adj x b) :
    ∃ a b c d : ι, X = {a, b, c, d} ∧ H.Adj a b ∧ H.Adj c d ∧
      ¬ H.Adj a c ∧ ¬ H.Adj a d ∧ ¬ H.Adj b c ∧ ¬ H.Adj b d := by
  obtain ⟨x, hx⟩ : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, ha, b, hb, _, _, hab, _, _⟩ := hchoose x hx
  obtain ⟨c, hc, d, hd, hca, hda, hcd, hac, had⟩ := hchoose a ha
  have hcb : c ≠ b := by
    intro h
    subst c
    exact hac hab
  have hdb : d ≠ b := by
    intro h
    subst d
    exact had hab
  have hsub : ({a, b, c, d} : Finset ι) ⊆ X := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hset : ({a, b, c, d} : Finset ι) = X := by
    apply eq_of_subset_of_card_le hsub
    simp [hcard, hab.ne, hca.symm, hda.symm, hcb.symm, hdb.symm, hcd.ne]
  obtain ⟨e, he, f, hf, heb, hfb, hef, hbe, hbf⟩ := hchoose b hb
  have hea : e ≠ a := by
    intro h
    subst e
    exact hbe hab.symm
  have hfa : f ≠ a := by
    intro h
    subst f
    exact hbf hab.symm
  have hePair : e = c ∨ e = d := by
    rw [← hset] at he
    simpa [hea, heb] using he
  have hfPair : f = c ∨ f = d := by
    rw [← hset] at hf
    simpa [hfa, hfb] using hf
  have hbcbd : ¬ H.Adj b c ∧ ¬ H.Adj b d := by
    rcases hePair with rfl | rfl <;> rcases hfPair with rfl | rfl
    · exact (hef.ne rfl).elim
    · exact ⟨hbe, hbf⟩
    · exact ⟨hbf, hbe⟩
    · exact (hef.ne rfl).elim
  exact ⟨a, b, c, d, hset.symm, hab, hcd, hac, had, hbcbd.1, hbcbd.2⟩

/-- In a six-high terminal of grade at least sixty and deficit at most four,
every selected high has grade at least nine. Grade eleven requires two deficit units,
and a high of grade at most eight has positive deficit. -/
theorem terminal_grade_ge_nine_of_six_highs {V : Type*} [DecidableEq V]
    (S : Finset V) (grade deficit : V → ℕ)
    (hcard : S.card = 6) (hgrade : 60 ≤ ∑ v ∈ S, grade v)
    (hcap : (∑ v ∈ S, deficit v) ≤ 4)
    (hmax : ∀ v ∈ S, grade v ≤ 11)
    (heleven : ∀ v ∈ S, grade v = 11 → 2 ≤ deficit v)
    (hpositive : ∀ v ∈ S, grade v ≤ 8 → 1 ≤ deficit v) :
    ∀ v ∈ S, 9 ≤ grade v := by
  intro v hv
  by_contra! hbad
  have hlow : grade v ≤ 8 := by omega
  have hdef := hpositive v hv hlow
  have hgrades := sum_erase_add S grade hv
  have hdeficits := sum_erase_add S deficit hv
  have hrest : (S.erase v).card = 5 := by
    rw [card_erase_of_mem hv, hcard]
  have hbound : (∑ w ∈ S.erase v, 2 * grade w) ≤
      ∑ w ∈ S.erase v, (20 + deficit w) := by
    apply sum_le_sum
    intro w hw
    have hwS := mem_of_mem_erase hw
    have hupper := hmax w hwS
    by_cases h : grade w = 11
    · have hpay := heleven w hwS h
      omega
    · omega
  rw [← mul_sum, sum_add_distrib, sum_const, hrest] at hbound
  simp only [nsmul_eq_mul] at hbound
  omega

end Erdos151.Order67
