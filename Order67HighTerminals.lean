import Order67Reduction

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

end Erdos151.Order67
