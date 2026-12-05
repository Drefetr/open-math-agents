import Order67FourFiveRootWidths
import Order67NineAnchorUntouchedDensity

/-! Two disjoint independent pairs sharpen the edge budget across a cut. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- At least four vertices in a four-clique-free graph contain an independent pair. -/
theorem independent_pair_of_four_le {n : Nat} {G : SimpleGraph (Fin n)} (hG : G.CliqueFree 4)
    {S : Finset (Fin n)} (hS : 4 ≤ S.card) :
    ∃ P ⊆ S, P.card = 2 ∧ G.IsIndepSet P := by
  obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq hS
  by_cases hPair : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ G.Adj x y
  · obtain ⟨x, hx, y, hy, hne, hAdj⟩ := hPair
    refine ⟨{x, y}, insert_subset (hTS hx) (singleton_subset_iff.mpr (hTS hy)), by simp [hne], ?_⟩
    intro u hu v hv huv h
    simp only [mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hAdj h
    · exact hAdj h.symm
    · exact huv rfl
  · exfalso
    apply hG T ⟨?_, hT⟩
    intro x hx y hy hne
    by_contra h
    exact hPair ⟨x, hx, y, hy, hne, h⟩

open Classical in
theorem four_five_cut_degree_budget {n s d : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {R Q : Finset (Fin n)} (hG : G.CliqueFree 4) (hQR : Q ⊆ R)
    (hS : (R \ Q).card = s) (hEnough : 6 ≤ s) (hInd : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hMin : ∀ x ∈ R, d ≤ (R.filter (G.Adj x)).card) :
    2 * (G.induce (Q : Set (Fin n))).edgeFinset.card + s * d +
      2 * (Q.card - 8) + (s - 4) * (d + 1 - s) ≤
      2 * (G.induce (R : Set (Fin n))).edgeFinset.card := by
  let S := R \ Q
  let w (x : Fin n) := (Q.filter (G.Adj x)).card
  let eS := (G.induce (S : Set (Fin n))).edgeFinset.card
  have hSub : S ⊆ R := sdiff_subset
  have hSep : Disjoint S Q := Finset.disjoint_left.mpr fun _ h hs => (mem_sdiff.mp h).2 hs
  have hUnion : Q ∪ S = R := union_sdiff_of_subset hQR
  have hSplit (x : Fin n) : (R.filter (G.Adj x)).card = w x + (S.filter (G.Adj x)).card := by
    rw [← hUnion, filter_union, card_union_of_disjoint (hSep.symm.mono (filter_subset _ _) (filter_subset _ _))]
  have hDegree (x : Fin n) (hx : x ∈ S) : d ≤ w x + (S.filter (G.Adj x)).card := by
    rw [← hSplit]
    exact hMin x (hSub hx)
  have hSum := sum_le_sum hDegree
  change S.card = s at hS
  rw [sum_const, smul_eq_mul, hS, sum_add_distrib, residue_internal_degree_sum] at hSum
  change s * d ≤ (∑ x ∈ S, w x) + 2 * eS at hSum
  have hPart := residue_induced_edge_partition (G := G) hQR
  change (G.induce (R : Set (Fin n))).edgeFinset.card =
    (G.induce (Q : Set (Fin n))).edgeFinset.card + eS + ∑ x ∈ S, w x at hPart
  obtain ⟨P, hPS, hPCard, hPInd⟩ := independent_pair_of_four_le hG (S := S) (by omega)
  have hRest : 4 ≤ (S \ P).card := by rw [card_sdiff_of_subset hPS, hS, hPCard]; omega
  obtain ⟨P', hP'SP, hP'Card, hP'Ind⟩ := independent_pair_of_four_le hG hRest
  have hP'S : P' ⊆ S := hP'SP.trans sdiff_subset
  have hDis : Disjoint P P' := Finset.disjoint_left.mpr fun _ hp hp' => (mem_sdiff.mp (hP'SP hp')).2 hp
  have hWidth {U : Finset (Fin n)} (hUS : U ⊆ S) (hU : U.card = 2) (hUI : G.IsIndepSet U) :
      Q.card - 8 ≤ ∑ x ∈ U, w x := by
    have h := four_five_independent_cut_width hG hInd (hUS.trans hSub) hQR
      (hSep.mono_left hUS) hUI (by omega) (by omega)
    rw [hU, show fourFiveCommonMissCap 2 = 8 by rfl] at h
    exact h
  let C := S \ (P ∪ P')
  have hPP' : P ∪ P' ⊆ S := union_subset hPS hP'S
  have hC : C.card = s - 4 := by
    rw [show C = S \ (P ∪ P') by rfl, card_sdiff_of_subset hPP', hS,
      card_union_of_disjoint hDis, hPCard, hP'Card]
  have hEach (x : Fin n) (hx : x ∈ C) : d + 1 - s ≤ w x := by
    have hxS : x ∈ S := sdiff_subset hx
    have hSub : S.filter (G.Adj x) ⊆ S.erase x := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
    have hCard := card_le_card hSub
    rw [card_erase_of_mem hxS, hS] at hCard
    have h := hDegree x hxS
    omega
  have hCWidth := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hC] at hCWidth
  have hCDis : Disjoint (P ∪ P') C :=
    Finset.disjoint_left.mpr fun _ hp hx => (mem_sdiff.mp hx).2 hp
  have hPartition : (P ∪ P') ∪ C = S := union_sdiff_of_subset hPP'
  have hTotal : (∑ x ∈ S, w x) = (∑ x ∈ P, w x) + (∑ x ∈ P', w x) + ∑ x ∈ C, w x := by
    rw [← hPartition, sum_union hCDis, sum_union hDis]
  have hWidthP := hWidth hPS hPCard hPInd
  have hWidthP' := hWidth hP'S hP'Card hP'Ind
  omega

open Classical in
theorem four_four_subset_card_lt_of_pair_cut {n z k floor d limit : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {R T : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hTR : T ⊆ R)
    (hOrder : R.card = z) (hLimit : (G.induce (R : Set (Fin n))).edgeFinset.card ≤ limit)
    (hIndR : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hIndT : ∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 3) (hEnough : 6 ≤ z - k)
    (hMin : ∀ x ∈ R, d ≤ (R.filter (G.Adj x)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → floor ≤ B.edgeFinset.card)
    (hGap : 2 * limit < 2 * floor + (z - k) * d + 2 * (k - 8) + (z - k - 4) * (d + 1 - (z - k))) :
    T.card < k := by
  by_contra! hLarge
  obtain ⟨Q, hQT, hQ⟩ := exists_subset_card_eq hLarge
  have hQR := hQT.trans hTR
  have hOutside : (R \ Q).card = z - k := by rw [card_sdiff_of_subset hQR, hOrder, hQ]
  have hE := induced_four_four_edge_floor hG hQ (fun J hJ => hIndT J (hJ.trans hQT)) hFloor
  have hCut := four_five_cut_degree_budget hG hQR hOutside hEnough hIndR hMin
  rw [hQ] at hCut
  change 2 * (G.induce (Q : Set (Fin n))).edgeFinset.card + (z - k) * d +
    2 * (k - 8) + (z - k - 4) * (d + 1 - (z - k)) ≤
      2 * (G.induce (R : Set (Fin n))).edgeFinset.card at hCut
  omega

open Classical in
theorem nine_anchor_size_two_cross_of_pair_cut {z k floor d limit : Nat}
    {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj] {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = z)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ limit)
    (hP : (privateGroup (G := G) I a).card = 2) (hEnough : 6 ≤ z - k)
    (hMin : ∀ x ∈ residue (G := G) I, d ≤ ((residue (G := G) I).filter (G.Adj x)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → floor ≤ B.edgeFinset.card)
    (hGap : 2 * limit < 2 * floor + (z - k) * d + 2 * (k - 8) + (z - k - 4) * (d + 1 - (z - k))) :
    z + 1 - k ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hTR : T ⊆ residue (G := G) I := fun _ ht => (mem_tenAnchorUntouched.mp ht).1
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ T) (hJI : G.IsIndepSet J) : J.card ≤ 3 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJ hJI
    omega
  have hSmall := four_four_subset_card_lt_of_pair_cut hG hTR hOrder hLimit
    (fun _ => nine_anchor_residue_independence_le_four hNo14 hI hSize) hInd hEnough hMin hFloor hGap
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + _ at hSpend
  omega

open Classical in
theorem nine_anchor_size_one_unique_cross_of_pair_cut {z k floor d limit : Nat}
    {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj] {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = z)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ limit)
    (hP : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hEnough : 6 ≤ z - k)
    (hMin : ∀ y ∈ residue (G := G) I, d ≤ ((residue (G := G) I).filter (G.Adj y)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → floor ≤ B.edgeFinset.card)
    (hGap : 2 * limit < 2 * floor + (z - k) * d + 2 * (k - 8) + (z - k - 4) * (d + 1 - (z - k))) :
    z - (k + 4) ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hRemaining⟩ := local_anchor_untouched_unique_split hNo14 hI ha hx
  change T.card = W.card + B.card + 1 at hT
  change (privateGroup (G := G) I a).card + B.card + I.card ≤ 14 at hB
  have hSub : W ⊆ residue (G := G) I := fun _ hy => (mem_tenAnchorUntouched.mp (sdiff_subset hy)).1
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ W) (hJInd : G.IsIndepSet J) : J.card ≤ 3 := by
    have h := hRemaining J hJ hJInd
    omega
  have hSmall := four_four_subset_card_lt_of_pair_cut hG hSub hOrder hLimit
    (fun _ => nine_anchor_residue_independence_le_four hNo14 hI hSize) hInd hEnough hMin hFloor hGap
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + _ at hSpend
  omega

end Erdos151.Order67
