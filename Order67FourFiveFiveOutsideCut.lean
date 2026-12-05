import Order67FourFiveFourOutsideCut

/-! A five-vertex cut against seventeen vertices contributes at least twenty edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem five_cut_pairs_or_triple {n : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hS : S.card = 5) :
    (∃ P ⊆ S, ∃ Q ⊆ S, P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q ∧ G.IsIndepSet P ∧ G.IsIndepSet Q) ∨
    ∃ J ⊆ S, J.card = 3 ∧ G.IsIndepSet J := by
  by_cases hPairs : ∃ P ⊆ S, ∃ Q ⊆ S,
      P.card = 2 ∧ Q.card = 2 ∧ Disjoint P Q ∧ G.IsIndepSet P ∧ G.IsIndepSet Q
  · exact Or.inl hPairs
  right
  obtain ⟨P, hPS, hP, hPI⟩ := independent_pair_of_four_le hG (S := S) (by omega)
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < P.card by omega)
  let T := S \ P
  have hT : T.card = 3 := by
    change (S \ P).card = 3
    rw [card_sdiff_of_subset hPS, hS, hP]
  have hTCl : G.IsClique (T : Set (Fin n)) := by
    intro u hu v hv huv
    by_contra hadj
    have hQ : ({u, v} : Finset (Fin n)) ⊆ T := insert_subset hu (singleton_subset_iff.mpr hv)
    have hDis : Disjoint P ({u, v} : Finset (Fin n)) :=
      Finset.disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (hQ hq)).2 hp
    exact hPairs ⟨P, hPS, {u, v}, hQ.trans sdiff_subset, hP, by simp [huv], hDis, hPI,
      independent_pair_of_not_adj hadj⟩
  have hMiss (a : Fin n) : ∃ u ∈ T, ¬ G.Adj a u := by
    by_contra! h
    exact hG _ ((show G.IsNClique 3 T from ⟨hTCl, hT⟩).insert h)
  obtain ⟨u, hu, hxu⟩ := hMiss x
  obtain ⟨v, hv, hyv⟩ := hMiss y
  have huP : u ∉ P := (mem_sdiff.mp hu).2
  have hvP : v ∉ P := (mem_sdiff.mp hv).2
  have hux : u ≠ x := fun h => huP (h.symm ▸ hx)
  have huy : u ≠ y := fun h => huP (h.symm ▸ hy)
  have hvx : v ≠ x := fun h => hvP (h.symm ▸ hx)
  have hvy : v ≠ y := fun h => hvP (h.symm ▸ hy)
  by_cases huv : u = v
  · subst v
    have hJ : G.IsIndepSet ({u, x, y} : Finset (Fin n)) := by
      rw [coe_insert]
      apply (independent_pair_of_not_adj (hPI hx hy hxy)).insert
      intro z hz _
      simp only [mem_coe, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨fun h => hxu h.symm, hxu⟩
      · exact ⟨fun h => hyv h.symm, hyv⟩
    exact ⟨{u, x, y}, insert_subset (sdiff_subset hu) (insert_subset (hPS hx)
      (singleton_subset_iff.mpr (hPS hy))), by simp [hux, huy, hxy], hJ⟩
  · exfalso
    have hDis : Disjoint ({x, u} : Finset (Fin n)) ({y, v} : Finset (Fin n)) := by
      apply Finset.disjoint_left.mpr
      intro z hzP hzQ
      simp only [mem_insert, mem_singleton] at hzP hzQ
      rcases hzP with hzP | hzP <;> rcases hzQ with hzQ | hzQ
      · exact hxy (hzP.symm.trans hzQ)
      · exact hvx (hzQ.symm.trans hzP)
      · exact huy (hzP.symm.trans hzQ)
      · exact huv (hzP.symm.trans hzQ)
    exact hPairs ⟨{x, u}, insert_subset (hPS hx) (singleton_subset_iff.mpr (sdiff_subset hu)),
      {y, v}, insert_subset (hPS hy) (singleton_subset_iff.mpr (sdiff_subset hv)),
      by simp [hux.symm], by simp [hvy.symm], hDis,
      independent_pair_of_not_adj hxu, independent_pair_of_not_adj hyv⟩

open Classical in
theorem four_five_five_outside_edge_floor_of_min_five {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {R Q : Finset (Fin n)} (hG : G.CliqueFree 4) (hQR : Q ⊆ R)
    (hQ : 14 ≤ Q.card) (hS : (R \ Q).card = 5)
    (hInd : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hMin : ∀ x ∈ R, 5 ≤ (R.filter (G.Adj x)).card) :
    (G.induce (Q : Set (Fin n))).edgeFinset.card + (if Q.card = 14 then 19 else 20) ≤
      (G.induce (R : Set (Fin n))).edgeFinset.card := by
  let S := R \ Q
  let w (x : Fin n) := (Q.filter (G.Adj x)).card
  let near := (G.induce (S : Set (Fin n))).edgeFinset.card
  have hUnion : Q ∪ S = R := union_sdiff_of_subset hQR
  have hDis : Disjoint Q S := Finset.disjoint_left.mpr fun _ hq hs => (mem_sdiff.mp hs).2 hq
  have hPart := residue_induced_edge_partition (G := G) hQR
  change (G.induce (R : Set (Fin n))).edgeFinset.card =
    (G.induce (Q : Set (Fin n))).edgeFinset.card + near + ∑ x ∈ S, w x at hPart
  change S.card = 5 at hS
  have hDegree (x : Fin n) (hx : x ∈ S) : 5 ≤ w x + (S.filter (G.Adj x)).card := by
    have h := hMin x (sdiff_subset hx)
    rwa [← hUnion, filter_union, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))] at h
  have hSum := sum_le_sum hDegree
  rw [sum_const, smul_eq_mul, hS, sum_add_distrib, residue_internal_degree_sum] at hSum
  change 5 * 5 ≤ (∑ x ∈ S, w x) + 2 * near at hSum
  by_cases hNear : near ≤ 5
  · split <;> omega
  have hOne (x : Fin n) (hx : x ∈ S) : 1 ≤ w x := by
    have hSub : S.filter (G.Adj x) ⊆ S.erase x := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
    have hCard := card_le_card hSub
    rw [card_erase_of_mem hx, hS] at hCard
    have h := hDegree x hx
    omega
  have hRest (P : Finset (Fin n)) (hPS : P ⊆ S) :
      (∑ x ∈ P, w x) + (5 - P.card) ≤ ∑ x ∈ S, w x := by
    let C := S \ P
    have hC : C.card = 5 - P.card := card_sdiff_of_subset hPS |>.trans (by rw [hS])
    have hCDis : Disjoint P C := Finset.disjoint_left.mpr fun _ hp hc => (mem_sdiff.mp hc).2 hp
    have hSum := sum_le_sum (s := C) (fun x hx => hOne x (sdiff_subset hx))
    rw [sum_const, smul_eq_mul, mul_one, hC] at hSum
    have hSplit : (∑ x ∈ S, w x) = (∑ x ∈ P, w x) + ∑ x ∈ C, w x := by
      rw [← union_sdiff_of_subset hPS, sum_union hCDis]
    omega
  have hWidth {P : Finset (Fin n)} (hPS : P ⊆ S) (hPI : G.IsIndepSet P)
      (hPlo : 2 ≤ P.card) (hPhi : P.card ≤ 4) :
      Q.card - fourFiveCommonMissCap P.card ≤ ∑ x ∈ P, w x :=
    four_five_independent_cut_width hG hInd (hPS.trans sdiff_subset) hQR
      (hDis.symm.mono_left hPS) hPI hPlo hPhi
  rcases five_cut_pairs_or_triple hG hS with ⟨P, hPS, T, hTS, hP, hT, hPT, hPI, hTI⟩ |
    ⟨J, hJS, hJ, hJI⟩
  · have hp := hWidth hPS hPI (by omega) (by omega)
    have ht := hWidth hTS hTI (by omega) (by omega)
    rw [hP, show fourFiveCommonMissCap 2 = 8 by rfl] at hp
    rw [hT, show fourFiveCommonMissCap 2 = 8 by rfl] at ht
    have h := hRest (P ∪ T) (union_subset hPS hTS)
    rw [sum_union hPT, card_union_of_disjoint hPT, hP, hT] at h
    split <;> omega
  · have hj := hWidth hJS hJI (by omega) (by omega)
    rw [hJ, show fourFiveCommonMissCap 3 = 3 by rfl] at hj
    have h := hRest J hJS
    rw [hJ] at h
    split <;> omega

open Classical in
theorem four_five_five_outside_edge_floor {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {R Q : Finset (Fin n)} (hG : G.CliqueFree 4) (hQR : Q ⊆ R)
    (hQ : 17 ≤ Q.card) (hS : (R \ Q).card = 5)
    (hInd : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hMin : ∀ x ∈ R, 5 ≤ (R.filter (G.Adj x)).card) :
    (G.induce (Q : Set (Fin n))).edgeFinset.card + 20 ≤
      (G.induce (R : Set (Fin n))).edgeFinset.card := by
  have h := four_five_five_outside_edge_floor_of_min_five hG hQR (by omega) hS hInd hMin
  rwa [if_neg (show Q.card ≠ 14 by omega)] at h

open Classical in
theorem nine_anchor_twenty_two_size_two_cross_at_least_six {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = 22)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 87)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hMin : ∀ x ∈ residue (G := G) I, 5 ≤ ((residue (G := G) I).filter (G.Adj x)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin 17)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      68 ≤ B.edgeFinset.card) :
    6 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 22 at hOrder
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 87 at hLimit
  change 6 ≤ crossContacts (G := G) I R a
  by_contra! hLow
  obtain ⟨Q, hQT, hQ⟩ := exists_subset_card_eq (show 17 ≤ T.card by omega)
  have hQR : Q ⊆ R := fun _ hx => (mem_tenAnchorUntouched.mp (hQT hx)).1
  have hOutside : (R \ Q).card = 5 := by rw [card_sdiff_of_subset hQR, hOrder, hQ]
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ Q) (hJI : G.IsIndepSet J) : J.card ≤ 3 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl (hJ.trans hQT) hJI
    omega
  have hE := induced_four_four_edge_floor hG hQ hInd hFloor
  have h := four_five_five_outside_edge_floor hG hQR (by omega) hOutside
    (fun _ => nine_anchor_residue_independence_le_four hNo14 hI hSize) hMin
  omega

end Erdos151.Order67
