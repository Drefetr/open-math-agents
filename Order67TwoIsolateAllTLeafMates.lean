import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! In the two-isolate all-`T` profile, the four leaves have no bare pair.
The only ingredients are the independent three-leaf supports at each `T`,
retention of the old high neighbors, and the high-degree bounds. -/

namespace Erdos151.Order67

open Finset SimpleGraph Classical

private theorem two_distinct_neighbors_of_card_one
    {n : Nat} {G : SimpleGraph (Fin n)} (H : Finset (Fin n))
    {x y z : Fin n} (hCard : (H.filter (G.Adj x)).card = 1)
    (hy : y ∈ H) (hz : z ∈ H) (hxy : G.Adj x y) (hxz : G.Adj x z) :
    y = z := by
  by_contra hne
  have hSub : ({y, z} : Finset (Fin n)) ⊆ H.filter (G.Adj x) := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact mem_filter.mpr ⟨hy, hxy⟩
    · exact mem_filter.mpr ⟨hz, hxz⟩
  have hLe := card_le_card hSub
  simp [hne] at hLe
  omega

private theorem row_contains_both_residual_leaves
    {n : Nat} {G : SimpleGraph (Fin n)}
    (V T : Finset (Fin n)) (rows : Fin n → Finset (Fin n))
    (hVCard : V.card = 4)
    (hRowsInd : ∀ t ∈ T, G.IsIndepSet (rows t))
    (hRowsV : ∀ t ∈ T, (rows t ∩ V).card = 3)
    {u v a b : Fin n}
    (hu : u ∈ V) (hv : v ∈ V) (ha : a ∈ V) (hb : b ∈ V)
    (huv : u ≠ v) (hua : u ≠ a) (hub : u ≠ b)
    (hva : v ≠ a) (hvb : v ≠ b) (hEdge : G.Adj u v) :
    ∀ t ∈ T, a ∈ rows t ∧ b ∈ rows t := by
  intro t ht
  let S := rows t ∩ V
  have hSCard : S.card = 3 := by simpa [S] using hRowsV t ht
  have hSInd : G.IsIndepSet S := by
    intro x hx y hy hxyne hxy
    have hx' : x ∈ rows t ∧ x ∈ V := by simpa [S, mem_inter] using hx
    have hy' : y ∈ rows t ∧ y ∈ V := by simpa [S, mem_inter] using hy
    have hxrow : x ∈ rows t := hx'.1
    have hyrow : y ∈ rows t := hy'.1
    exact hRowsInd t ht hxrow hyrow hxyne hxy
  have hNeither : ¬ (u ∈ S ∧ v ∈ S) := by
    rintro ⟨hus, hvs⟩
    have hus' : u ∈ rows t ∧ u ∈ V := by simpa [S, mem_inter] using hus
    have hvs' : v ∈ rows t ∧ v ∈ V := by simpa [S, mem_inter] using hvs
    exact hRowsInd t ht hus'.1 hvs'.1 huv hEdge
  have haS : a ∈ S := by
    by_contra has
    have hSub : S ⊆ V.erase a := by
      intro x hx
      change x ∈ rows t ∩ V at hx
      have hx' : x ∈ rows t ∧ x ∈ V := by simpa [S, mem_inter] using hx
      have hxa : x ≠ a := by
        intro h
        subst x
        exact has (by simpa [S, mem_inter] using hx')
      exact mem_erase.mpr ⟨hxa, hx'.2⟩
    have hEq : S = V.erase a := by
      apply eq_of_subset_of_card_le hSub
      have hCardErase : (V.erase a).card = 3 := by simp [hVCard, ha]
      rw [hSCard, hCardErase]
    have hus : u ∈ S := by
      rw [hEq]
      simp [hu, hua]
    have hvs : v ∈ S := by
      rw [hEq]
      simp [hv, hva]
    exact hNeither ⟨hus, hvs⟩
  have hbS : b ∈ S := by
    by_contra hbs
    have hSub : S ⊆ V.erase b := by
      intro x hx
      change x ∈ rows t ∩ V at hx
      have hx' : x ∈ rows t ∧ x ∈ V := by simpa [S, mem_inter] using hx
      have hxb : x ≠ b := by
        intro h
        subst x
        exact hbs (by simpa [S, mem_inter] using hx')
      exact mem_erase.mpr ⟨hxb, hx'.2⟩
    have hEq : S = V.erase b := by
      apply eq_of_subset_of_card_le hSub
      have hCardErase : (V.erase b).card = 3 := by simp [hVCard, hb]
      rw [hSCard, hCardErase]
    have hus : u ∈ S := by
      rw [hEq]
      simp [hu, hub]
    have hvs : v ∈ S := by
      rw [hEq]
      simp [hv, hvb]
    exact hNeither ⟨hus, hvs⟩
  have ha' : a ∈ rows t ∧ a ∈ V := by simpa [S, mem_inter] using haS
  have hb' : b ∈ rows t ∧ b ∈ V := by simpa [S, mem_inter] using hbS
  exact ⟨ha'.1, hb'.1⟩

/-- With two isolated marks and eight `(10,7)` nonmarks, each `T` terminal
chooses three of the four leaves. There can be no bare leaf pair, so every
leaf's unique high mate is one of the eight `T` vertices. Degrees here are
restricted to the twelve high vertices `V ∪ T`; the ambient graph may also
contain low vertices. -/
theorem six_mark_two_isolate_all_t_leaf_mates
    {n : Nat} {G : SimpleGraph (Fin n)}
    (V T : Finset (Fin n)) (rows : Fin n → Finset (Fin n))
    (hVCard : V.card = 4) (hTCard : T.card = 8)
    (hVTDisj : Disjoint V T)
    (hVdeg : ∀ v ∈ V, ((V ∪ T).filter (G.Adj v)).card = 1)
    (hTdeg : ∀ t ∈ T, ((V ∪ T).filter (G.Adj t)).card = 3)
    (hRowsInd : ∀ t ∈ T, G.IsIndepSet (rows t))
    (hRowsV : ∀ t ∈ T, (rows t ∩ V).card = 3)
    (hRetain : ∀ t ∈ T, ∀ y ∈ V ∪ T, G.Adj t y → y ∈ rows t) :
    ∀ v ∈ V, (T.filter (G.Adj v)).card = 1 := by
  classical
  have hNoPair : ∀ ⦃u v⦄, u ∈ V → v ∈ V → G.Adj u v → False := by
    intro u v hu hv huv
    have huvne : u ≠ v := huv.ne
    let rest := (V.erase u).erase v
    have hvAfter : v ∈ V.erase u := mem_erase.mpr ⟨huvne.symm, hv⟩
    have hRestCard : rest.card = 2 := by
      dsimp [rest]
      rw [card_erase_of_mem hvAfter, card_erase_of_mem hu]
      omega
    obtain ⟨a, b, habne, hRest⟩ := card_eq_two.mp hRestCard
    have haRest : a ∈ rest := by simp [hRest]
    have hbRest : b ∈ rest := by simp [hRest]
    have haV : a ∈ V := (mem_erase.mp (mem_erase.mp haRest).2).2
    have hbV : b ∈ V := (mem_erase.mp (mem_erase.mp hbRest).2).2
    have hua : u ≠ a := by
      intro h
      subst a
      exact (mem_erase.mp (mem_erase.mp haRest).2).1 rfl
    have hub : u ≠ b := by
      intro h
      subst b
      exact (mem_erase.mp (mem_erase.mp hbRest).2).1 rfl
    have hva : v ≠ a := by
      intro h
      subst a
      exact (mem_erase.mp haRest).1 rfl
    have hvb : v ≠ b := by
      intro h
      subst b
      exact (mem_erase.mp hbRest).1 rfl
    have hab : a ≠ b := habne
    have hVeq : V = {u, v, a, b} := by
      ext x
      constructor
      · intro hx
        by_cases hxu : x = u
        · simp [hxu]
        by_cases hxv : x = v
        · simp [hxv]
        have hxRest : x ∈ rest := by
          simp [rest, hx, hxu, hxv]
        rw [hRest] at hxRest
        simp only [mem_insert, mem_singleton] at hxRest
        rcases hxRest with rfl | rfl
        · simp
        · simp
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with h | h | h | h
        · simpa [h] using hu
        · simpa [h] using hv
        · simpa [h] using haV
        · simpa [h] using hbV
    have hTNonempty : T.Nonempty := by
      have : 0 < T.card := by omega
      exact card_pos.mp this
    have hResidual := row_contains_both_residual_leaves V T rows hVCard
      hRowsInd hRowsV hu hv haV hbV huvne hua hub hva hvb huv
    have habNo : ¬ G.Adj a b := by
      intro habEdge
      obtain ⟨t, ht⟩ := hTNonempty
      have hh := hResidual t ht
      have hArow : a ∈ rows t := hh.1
      have hBrow : b ∈ rows t := hh.2
      have hne : a ≠ b := hab
      exact hRowsInd t ht hArow hBrow hne habEdge
    let H := V ∪ T
    have hMateExists : (H.filter (G.Adj a)).Nonempty := by
      have : 0 < (H.filter (G.Adj a)).card := by rw [hVdeg a haV]; omega
      exact card_pos.mp this
    obtain ⟨w, hw⟩ := hMateExists
    have hwH : w ∈ H := (mem_filter.mp hw).1
    have haw : G.Adj a w := (mem_filter.mp hw).2
    have habNo : ¬ G.Adj a b := by
      intro habEdge
      obtain ⟨t, ht⟩ := hTNonempty
      have hh := hResidual t ht
      have hArow : a ∈ rows t := hh.1
      have hBrow : b ∈ rows t := hh.2
      exact hRowsInd t ht hArow hBrow hab habEdge
    have hwT : w ∈ T := by
      rcases mem_union.mp hwH with hwV | hwT
      · rw [hVeq] at hwV
        simp only [mem_insert, mem_singleton] at hwV
        rcases hwV with hwU | hwV | hwA | hwB
        · subst w
          have hUnique := two_distinct_neighbors_of_card_one H (hVdeg u hu)
            (mem_union_left _ hv) (mem_union_left _ haV) huv haw.symm
          exact False.elim (hva hUnique)
        · subst w
          have hUnique := two_distinct_neighbors_of_card_one H (hVdeg v hv)
            (mem_union_left _ hu) (mem_union_left _ haV) huv.symm haw.symm
          exact False.elim (hua hUnique)
        · subst w
          exact False.elim (G.irrefl haw)
        · subst w
          exact False.elim (habNo haw)
      · exact hwT
    have hNoTMateNeighbors : ∀ z ∈ T, ¬ G.Adj w z := by
      intro z hz hwz
      have haRow := (hResidual z hz).1
      have hwRow := hRetain z hz w (mem_union_right _ hwT) hwz.symm
      have hawNe : a ≠ w := by
        intro heq
        subst w
        exact (disjoint_left.mp hVTDisj) haV hwT
      exact hRowsInd z hz haRow hwRow hawNe haw
    have hNeighborsSub : (H.filter (G.Adj w)) ⊆ {a, b} := by
      intro z hz
      have hzH := (mem_filter.mp hz).1
      have hwz := (mem_filter.mp hz).2
      rcases mem_union.mp hzH with hzV | hzT
      · rw [hVeq] at hzV
        simp only [mem_insert, mem_singleton] at hzV
        rcases hzV with hzU | hzV | hzA | hzB
        · subst z
          have hwH' : w ∈ H := mem_union_right _ hwT
          have hUnique := two_distinct_neighbors_of_card_one H (hVdeg u hu)
            (mem_union_left _ hv) hwH' huv hwz.symm
          have hwV : w ∈ V := hUnique ▸ hv
          exact False.elim ((disjoint_left.mp hVTDisj) hwV hwT)
        · subst z
          have hwH' : w ∈ H := mem_union_right _ hwT
          have hUnique := two_distinct_neighbors_of_card_one H (hVdeg v hv)
            (mem_union_left _ hu) hwH' huv.symm hwz.symm
          have hwV : w ∈ V := hUnique ▸ hu
          exact False.elim ((disjoint_left.mp hVTDisj) hwV hwT)
        · simpa using Or.inl hzA
        · simpa using Or.inr hzB
      · exact False.elim (hNoTMateNeighbors z hzT hwz)
    have hNeighborBound := card_le_card hNeighborsSub
    have hTwoBound : (H.filter (G.Adj w)).card ≤ 2 := by
      simpa [hab] using hNeighborBound
    rw [hTdeg w hwT] at hTwoBound
    omega
  have hNoVV : ∀ v ∈ V, ∀ w ∈ V, ¬ G.Adj v w := by
    intro v hv w hw hvw
    exact hNoPair hv hw hvw
  intro v hv
  let H := V ∪ T
  have hNcard : (H.filter (G.Adj v)).card = 1 := hVdeg v hv
  have hNnonempty : (H.filter (G.Adj v)).Nonempty := by
    have hp : 0 < (H.filter (G.Adj v)).card := by omega
    exact card_pos.mp hp
  obtain ⟨w, hw⟩ := hNnonempty
  have hwH : w ∈ H := (mem_filter.mp hw).1
  have hvw : G.Adj v w := (mem_filter.mp hw).2
  have hwT : w ∈ T := by
    rcases mem_union.mp hwH with hwV | hwT
    · exact False.elim (hNoVV v hv w hwV hvw)
    · exact hwT
  have hEq : H.filter (G.Adj v) = T.filter (G.Adj v) := by
    ext x
    constructor
    · intro hx
      have hxH := (mem_filter.mp hx).1
      have hxAdj := (mem_filter.mp hx).2
      rcases mem_union.mp hxH with hxV | hxT
      · have : False := hNoVV v hv x hxV hxAdj
        exact this.elim
      · exact mem_filter.mpr ⟨hxT, hxAdj⟩
    · intro hx
      have hxT := (mem_filter.mp hx).1
      have hxAdj := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_union_right _ hxT, hxAdj⟩
  rw [← hEq]
  exact hNcard

end Erdos151.Order67
