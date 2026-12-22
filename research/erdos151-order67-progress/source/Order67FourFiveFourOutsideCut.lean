import Order67FourFiveOutsideCut

/-! Edge contributions from four vertices outside a large subset. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem independent_pair_of_not_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (h : ¬ G.Adj x y) : G.IsIndepSet ({x, y} : Finset V) := by
  intro u hu v hv hne huv
  simp only [mem_coe, mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hne rfl
  · exact h huv
  · exact h huv.symm
  · exact hne rfl

open Classical in
private theorem two_independent_pairs_of_small_four {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    (hE : G.edgeFinset.card ≤ 2) :
    ∃ P Q : Finset (Fin 4), P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q ∧
      G.IsIndepSet P ∧ G.IsIndepSet Q := by
  by_cases h₀ : ¬ G.Adj 0 1 ∧ ¬ G.Adj 2 3
  · exact ⟨{0, 1}, {2, 3}, by decide, by decide, by decide,
      independent_pair_of_not_adj h₀.1, independent_pair_of_not_adj h₀.2⟩
  by_cases h₁ : ¬ G.Adj 0 2 ∧ ¬ G.Adj 1 3
  · exact ⟨{0, 2}, {1, 3}, by decide, by decide, by decide,
      independent_pair_of_not_adj h₁.1, independent_pair_of_not_adj h₁.2⟩
  by_cases h₂ : ¬ G.Adj 0 3 ∧ ¬ G.Adj 1 2
  · exact ⟨{0, 3}, {1, 2}, by decide, by decide, by decide,
      independent_pair_of_not_adj h₂.1, independent_pair_of_not_adj h₂.2⟩
  let A : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
  let B : Finset (Sym2 (Fin 4)) := {s(0, 2), s(1, 3)}
  let C : Finset (Sym2 (Fin 4)) := {s(0, 3), s(1, 2)}
  have hNot₀ : (A ∩ G.edgeFinset).Nonempty := by
    by_contra h
    exact h₀ ⟨fun hx => h ⟨s(0, 1), mem_inter.mpr ⟨by decide, G.mem_edgeFinset.mpr hx⟩⟩,
      fun hx => h ⟨s(2, 3), mem_inter.mpr ⟨by decide, G.mem_edgeFinset.mpr hx⟩⟩⟩
  have hNot₁ : (B ∩ G.edgeFinset).Nonempty := by
    by_contra h
    exact h₁ ⟨fun hx => h ⟨s(0, 2), mem_inter.mpr ⟨by decide, G.mem_edgeFinset.mpr hx⟩⟩,
      fun hx => h ⟨s(1, 3), mem_inter.mpr ⟨by decide, G.mem_edgeFinset.mpr hx⟩⟩⟩
  have hNot₂ : (C ∩ G.edgeFinset).Nonempty := by
    by_contra h
    exact h₂ ⟨fun hx => h ⟨s(0, 3), mem_inter.mpr ⟨by decide, G.mem_edgeFinset.mpr hx⟩⟩,
      fun hx => h ⟨s(1, 2), mem_inter.mpr ⟨by decide, G.mem_edgeFinset.mpr hx⟩⟩⟩
  obtain ⟨a, ha⟩ := hNot₀
  obtain ⟨b, hb⟩ := hNot₁
  obtain ⟨c, hc⟩ := hNot₂
  have hab : a ≠ b := by
    intro h
    exact (Finset.disjoint_left.mp (show Disjoint A B by decide) (mem_inter.mp ha).1)
      (h.symm ▸ (mem_inter.mp hb).1)
  have hac : a ≠ c := by
    intro h
    exact (Finset.disjoint_left.mp (show Disjoint A C by decide) (mem_inter.mp ha).1)
      (h.symm ▸ (mem_inter.mp hc).1)
  have hbc : b ≠ c := by
    intro h
    exact (Finset.disjoint_left.mp (show Disjoint B C by decide) (mem_inter.mp hb).1)
      (h.symm ▸ (mem_inter.mp hc).1)
  have hSub : ({a, b, c} : Finset (Sym2 (Fin 4))) ⊆ G.edgeFinset :=
    insert_subset (mem_inter.mp ha).2
      (insert_subset (mem_inter.mp hb).2 (singleton_subset_iff.mpr (mem_inter.mp hc).2))
  have h := card_le_card hSub
  rw [show ({a, b, c} : Finset (Sym2 (Fin 4))).card = 3 by simp [hab, hac, hbc]] at h
  omega

open Classical in
private theorem two_independent_pairs_of_sparse_four_cut {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {S : Finset (Fin n)} (hS : S.card = 4)
    (hE : (G.induce (S : Set (Fin n))).edgeFinset.card ≤ 2) :
    ∃ P ⊆ S, ∃ Q ⊆ S, P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q ∧
      G.IsIndepSet P ∧ G.IsIndepSet Q := by
  let e : Fin 4 ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hS)).symm
  let f : Fin 4 ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (G.induce (S : Set (Fin n))).comap e
  have ht := (Iso.comap e (G.induce (S : Set (Fin n)))).card_edgeFinset_eq
  obtain ⟨P, Q, hP, hQ, hDis, hPI, hQI⟩ := two_independent_pairs_of_small_four (ht.trans_le hE)
  have hSub (T : Finset (Fin 4)) : T.map f ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (e i).property
  have hMap {T : Finset (Fin 4)} (hT : B.IsIndepSet T) : G.IsIndepSet (T.map f) := by
    intro x hx y hy hne hAdj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hT hi hj (fun h => hne (congrArg f h)) hAdj
  have hDis' : Disjoint (P.map f) (Q.map f) := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    obtain ⟨i, hi, hix⟩ := mem_map.mp hxP
    obtain ⟨j, hj, hjx⟩ := mem_map.mp hxQ
    have hij := f.injective (hix.trans hjx.symm)
    exact Finset.disjoint_left.mp hDis hi (hij.symm ▸ hj)
  exact ⟨P.map f, hSub P, Q.map f, hSub Q, by rwa [card_map], by rwa [card_map],
    hDis', hMap hPI, hMap hQI⟩

open Classical in
theorem four_five_four_outside_edge_floor {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {R Q : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hQR : Q ⊆ R) (hQ : 16 ≤ Q.card) (hS : (R \ Q).card = 4)
    (hInd : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4) :
    (G.induce (Q : Set (Fin n))).edgeFinset.card + (Q.card - 5) ≤
      (G.induce (R : Set (Fin n))).edgeFinset.card := by
  let S := R \ Q
  let w (x : Fin n) := (Q.filter (G.Adj x)).card
  let near := (G.induce (S : Set (Fin n))).edgeFinset.card
  have hWidth {P : Finset (Fin n)} (hPS : P ⊆ S) (hP : P.card = 2) (hPI : G.IsIndepSet P) :
      Q.card - 8 ≤ ∑ x ∈ P, w x := by
    have hSep : Disjoint P Q := Finset.disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (hPS hp)).2 hq
    have h := four_five_independent_cut_width hG hInd (hPS.trans sdiff_subset) hQR hSep hPI (by omega) (by omega)
    rw [hP, show fourFiveCommonMissCap 2 = 8 by rfl] at h
    exact h
  have hPart := residue_induced_edge_partition (G := G) hQR
  change (G.induce (R : Set (Fin n))).edgeFinset.card =
    (G.induce (Q : Set (Fin n))).edgeFinset.card + near + ∑ x ∈ S, w x at hPart
  by_cases hNear : near ≤ 2
  · obtain ⟨P, hPS, T, hTS, hP, hT, hSep, hPI, hTI⟩ := two_independent_pairs_of_sparse_four_cut hS hNear
    have h := sum_le_sum_of_subset_of_nonneg (f := w) (union_subset hPS hTS) (fun _ _ _ => Nat.zero_le _)
    rw [sum_union hSep] at h
    change (∑ x ∈ P, w x) + (∑ x ∈ T, w x) ≤ ∑ x ∈ S, w x at h
    have hP' := hWidth hPS hP hPI
    have hT' := hWidth hTS hT hTI
    omega
  · obtain ⟨P, hPS, hP, hPI⟩ := independent_pair_of_four_le hG (S := S) (by exact hS.ge)
    have h := (hWidth hPS hP hPI).trans
      (sum_le_sum_of_subset_of_nonneg hPS (fun _ _ _ => Nat.zero_le _))
    omega

open Classical in
theorem four_five_four_outside_edge_floor_of_min_four {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {R Q : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hQR : Q ⊆ R) (hQ : 13 ≤ Q.card) (hS : (R \ Q).card = 4)
    (hInd : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hMin : ∀ x ∈ R, 4 ≤ (R.filter (G.Adj x)).card) :
    (G.induce (Q : Set (Fin n))).edgeFinset.card + 12 ≤
      (G.induce (R : Set (Fin n))).edgeFinset.card := by
  let S := R \ Q
  let w (x : Fin n) := (Q.filter (G.Adj x)).card
  let near := (G.induce (S : Set (Fin n))).edgeFinset.card
  have hUnion : Q ∪ S = R := union_sdiff_of_subset hQR
  have hDis : Disjoint Q S := Finset.disjoint_left.mpr fun _ hq hs => (mem_sdiff.mp hs).2 hq
  have hPart := residue_induced_edge_partition (G := G) hQR
  change (G.induce (R : Set (Fin n))).edgeFinset.card =
    (G.induce (Q : Set (Fin n))).edgeFinset.card + near + ∑ x ∈ S, w x at hPart
  change S.card = 4 at hS
  have hDegree (x : Fin n) (hx : x ∈ S) : 4 ≤ w x + (S.filter (G.Adj x)).card := by
    have h := hMin x (sdiff_subset hx)
    rwa [← hUnion, filter_union, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))] at h
  have hSum := sum_le_sum hDegree
  rw [sum_const, smul_eq_mul, hS, sum_add_distrib, residue_internal_degree_sum] at hSum
  change 4 * 4 ≤ (∑ x ∈ S, w x) + 2 * near at hSum
  by_cases hNear : near ≤ 4
  · omega
  obtain ⟨P, hPS, hP, hPI⟩ := independent_pair_of_four_le hG (S := S) (by omega)
  have hWidth := four_five_independent_cut_width hG hInd (hPS.trans sdiff_subset) hQR
    (hDis.symm.mono_left hPS) hPI (by omega) (by omega)
  rw [hP, show fourFiveCommonMissCap 2 = 8 by rfl] at hWidth
  change Q.card - 8 ≤ ∑ x ∈ P, w x at hWidth
  let T := S \ P
  have hT : T.card = 2 := by change (S \ P).card = 2; rw [card_sdiff_of_subset hPS, hS, hP]
  have hEach (x : Fin n) (hx : x ∈ T) : 1 ≤ w x := by
    have hxS := sdiff_subset hx
    have hSub : S.filter (G.Adj x) ⊆ S.erase x := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
    have hCard := card_le_card hSub
    rw [card_erase_of_mem hxS, hS] at hCard
    have h := hDegree x hxS
    omega
  have hW := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hT] at hW
  have hPDis : Disjoint P T := Finset.disjoint_left.mpr fun _ hp ht => (mem_sdiff.mp ht).2 hp
  have hSplit : (∑ x ∈ S, w x) = (∑ x ∈ P, w x) + ∑ x ∈ T, w x := by
    rw [← union_sdiff_of_subset hPS, sum_union hPDis]
  omega

open Classical in
theorem nine_anchor_size_two_cross_of_four_outside {k floor limit : Nat}
    {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj] {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = k + 4) (hK : 16 ≤ k)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ limit)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      floor ≤ B.edgeFinset.card)
    (hGap : limit < floor + (k - 5)) :
    5 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = k + 4 at hOrder
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ limit at hLimit
  change 5 ≤ crossContacts (G := G) I R a
  by_contra! hLow
  obtain ⟨Q, hQT, hQ⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
  have hQR : Q ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp (hQT hx)).1
  have hOutside : (R \ Q).card = 4 := by rw [card_sdiff_of_subset hQR, hOrder, hQ]; omega
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ Q) (hJI : G.IsIndepSet J) : J.card ≤ 3 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl (hJ.trans hQT) hJI
    omega
  have hE := induced_four_four_edge_floor hG hQ hInd hFloor
  have h := four_five_four_outside_edge_floor hG hQR (by omega) hOutside
    (fun _ => nine_anchor_residue_independence_le_four hNo14 hI hSize)
  rw [hQ] at h
  omega

end Erdos151.Order67
