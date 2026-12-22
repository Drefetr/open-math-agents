import Order67FourFiveNineteenRoot
import Order67FourFiveFourOutsideCut
import Order67FourFiveVertexDeletion

/-! Counting degree-five vertices in a hypothetical 56-edge graph of order nineteen. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nineteen_edge56_absurd_of_three_high_lows_independent {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 56)
    (hFloor : ∀ (B : SimpleGraph (Fin 18)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → 49 ≤ B.edgeFinset.card)
    (hUpperNeighbor : ∀ x, G.degree x = 5 → ∀ y, G.Adj x y → G.degree y ≤ 6)
    (hCountHigh : ∀ x, G.degree x = 5 → ((G.neighborFinset x).filter fun y => 6 ≤ G.degree y).card ≤ 3)
    (hThreeHigh : ∀ x y, G.degree x = 5 → G.degree y = 5 →
      ((G.neighborFinset x).filter fun z => 6 ≤ G.degree z).card = 3 →
      ((G.neighborFinset y).filter fun z => 6 ≤ G.degree z).card = 3 → ¬ G.Adj x y) : False := by
  have hMin := four_five_nineteen_sparse_min_degree hG hGc (by omega)
  have hMax (x : Fin 19) : G.degree x ≤ 7 := by
    have h := four_five_degree_budget_of_deletion hG hGc hFloor x
    omega
  let H := (univ : Finset (Fin 19)).filter fun x => 6 ≤ G.degree x
  let L := univ \ H
  let B := H.filter fun x => 7 ≤ G.degree x
  let p (x : Fin 19) := (H.filter (G.Adj x)).card
  let l (x : Fin 19) := (L.filter (G.Adj x)).card
  have hSubB : B ⊆ H := filter_subset _ _
  have hDis : Disjoint H L := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hUnion : H ∪ L = univ := union_sdiff_of_subset (subset_univ H)
  have hCount : H.card + L.card = 19 := by
    rw [← card_union_of_disjoint hDis, hUnion, card_univ, Fintype.card_fin]
  have hLow (x : Fin 19) (hx : x ∈ L) : G.degree x = 5 := by
    have h := hMin x
    by_contra! hne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hLowSum : (∑ x ∈ L, G.degree x) = 5 * L.card := by
    rw [sum_congr rfl hLow, sum_const, smul_eq_mul, Nat.mul_comm]
  have hHighSum : (∑ x ∈ H, G.degree x) = 6 * H.card + B.card := by
    have hDegree (x : Fin 19) (hx : x ∈ H) : G.degree x = 6 + (if 7 ≤ G.degree x then 1 else 0) := by
      have hLo := (mem_filter.mp hx).2
      have hHi := hMax x
      split <;> omega
    rw [sum_congr rfl hDegree, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
    change H.card * 6 + B.card * 1 = 6 * H.card + B.card
    omega
  have hBCount : L.card = B.card + 2 := by
    have h := G.sum_degrees_eq_twice_card_edges
    rw [← hUnion, sum_union hDis, hHighSum, hLowSum, hEdges] at h
    omega
  have hP (x : Fin 19) : H.filter (G.Adj x) = (G.neighborFinset x).filter (fun y => 6 ≤ G.degree y) := by
    ext y
    simp [H, G.mem_neighborFinset, and_comm]
  have hCross (x : Fin 19) (hx : x ∈ L) : p x ≤ 3 := by
    change (H.filter (G.Adj x)).card ≤ 3
    rw [hP x]
    exact hCountHigh x (hLow x hx)
  have hAnti (x : Fin 19) (hx : x ∈ L) (y : Fin 19) (hy : y ∈ B) : ¬ G.Adj x y := by
    intro hxy
    have hlo := (mem_filter.mp hy).2
    have hhi := hUpperNeighbor x (hLow x hx) y hxy
    omega
  have hDegreeSplit (x : Fin 19) : G.degree x = p x + l x := by
    have hEq : G.neighborFinset x = (univ : Finset (Fin 19)).filter (G.Adj x) := by
      ext y
      simp [G.mem_neighborFinset]
    change G.degree x = (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card
    rw [← G.card_neighborFinset_eq_degree, hEq, ← hUnion, filter_union,
      card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hInternal (x : Fin 19) (hx : x ∈ L) : l x ≤ L.card - 1 := by
    have hN : L.filter (G.Adj x) ⊆ L.erase x := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, (mem_filter.mp hy).1⟩
    have h := card_le_card hN
    rwa [card_erase_of_mem hx] at h
  have hLMin : 3 ≤ L.card := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < L.card by omega)
    have h1 := hCross v hv
    have h2 := hInternal v hv
    have h3 := hDegreeSplit v
    have h4 := hLow v hv
    omega
  have hCut {P T : Finset (Fin 19)} (hPL : P ⊆ L) (hTH : T ⊆ H)
      (hPlo : 2 ≤ P.card) (hPhi : P.card ≤ 4) (hPI : G.IsIndepSet P) :
      T.card - fourFiveCommonMissCap P.card ≤ ∑ x ∈ P, (T.filter (G.Adj x)).card :=
    four_five_independent_cut_width hG (R := univ) (fun _ _ => four_five_independent_card_le_four hGc)
      (subset_univ P) (subset_univ T) (hDis.symm.mono hPL hTH) hPI hPlo hPhi
  have hInd2 (J : Finset (Fin 19)) (hJL : J ⊆ L) (hJI : G.IsIndepSet J) : J.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hTJ, hT⟩ := exists_subset_card_eq (show 3 ≤ J.card by omega)
    have hTL := hTJ.trans hJL
    have hTI := hJI.mono (coe_subset.mpr hTJ)
    by_cases hCase : 13 ≤ H.card
    · have hWidth := hCut hTL Subset.rfl (by omega) (by omega) hTI
      rw [hT, show fourFiveCommonMissCap 3 = 3 by rfl] at hWidth
      have hTotal := sum_le_sum (s := T) (fun x hx => hCross x (hTL hx))
      rw [sum_const, smul_eq_mul, hT] at hTotal
      change H.card - 3 ≤ ∑ x ∈ T, p x at hWidth
      omega
    · have hWidth := hCut hTL hSubB (by omega) (by omega) hTI
      have hNone (x : Fin 19) (hx : x ∈ T) : (B.filter (G.Adj x)).card = 0 := by
        have h : B.filter (G.Adj x) = ∅ := filter_false_of_mem fun y hy => hAnti x (hTL hx) y hy
        rw [h, card_empty]
      rw [hT, show fourFiveCommonMissCap 3 = 3 by rfl, sum_congr rfl hNone, sum_const_zero] at hWidth
      omega
  have hLMax := card_le_eight_of_independent_two hG hInd2
  let D := L.filter fun x => p x = 3
  let U := L \ D
  have hDSub : D ⊆ L := filter_subset _ _
  have hDSize : D.card ≤ 2 := hInd2 D hDSub (by
    intro x hx y hy _
    obtain ⟨hxL, hx3⟩ := mem_filter.mp hx
    obtain ⟨hyL, hy3⟩ := mem_filter.mp hy
    rw [show p x = ((G.neighborFinset x).filter fun z => 6 ≤ G.degree z).card from congrArg card (hP x)] at hx3
    rw [show p y = ((G.neighborFinset y).filter fun z => 6 ≤ G.degree z).card from congrArg card (hP y)] at hy3
    exact hThreeHigh x y (hLow x hxL) (hLow y hyL) hx3 hy3)
  have hUCard : U.card = L.card - D.card := card_sdiff_of_subset hDSub
  have hUSub : U ⊆ L := sdiff_subset
  have hSmall (x : Fin 19) (hx : x ∈ U) : p x ≤ 2 := by
    have h3 := hCross x (hUSub hx)
    by_contra! hne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hUSub hx, by omega⟩)
  have hPair (x y : Fin 19) (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) (hxy : ¬ G.Adj x y) :
      H.card - 8 ≤ p x + p y := by
    have h := hCut (P := {x, y}) (T := H) (insert_subset hx (singleton_subset_iff.mpr hy))
      Subset.rfl (by simp [hne]) (by simp [hne]) (independent_pair_of_not_adj hxy)
    rw [card_pair hne, show fourFiveCommonMissCap 2 = 8 by rfl, sum_pair hne] at h
    exact h
  have hPairCap {k : Nat} (hSize : 4 ≤ L.card) (hCap : ∀ x ∈ L, p x ≤ k) : H.card ≤ 8 + 2 * k := by
    obtain ⟨P, hPL, hPC, hPI⟩ := independent_pair_of_four_le hG hSize
    have hWidth := hCut hPL Subset.rfl (by omega) (by omega) hPI
    rw [hPC, show fourFiveCommonMissCap 2 = 8 by rfl] at hWidth
    have hTotal := sum_le_sum (s := P) (fun x hx => hCap x (hPL hx))
    rw [sum_const, smul_eq_mul, hPC] at hTotal
    change H.card - 8 ≤ ∑ x ∈ P, p x at hWidth
    omega
  have hInternalLower (x : Fin 19) (hx : x ∈ L) : L.card - 4 ≤ l x := by
    let M := L \ insert x (L.filter (G.Adj x))
    have hM (y : Fin 19) (hy : y ∈ M) : y ∈ L ∧ y ≠ x ∧ ¬ G.Adj x y := by
      obtain ⟨hyL, hyN⟩ := mem_sdiff.mp hy
      exact ⟨hyL, fun he => hyN (mem_insert.mpr (Or.inl he)), fun h =>
        hyN (mem_insert_of_mem (mem_filter.mpr ⟨hyL, h⟩))⟩
    have hCl : G.IsClique (M : Set (Fin 19)) := by
      intro y hy z hz hne
      by_contra hyz
      obtain ⟨hyL, hyx, hxy⟩ := hM y hy
      obtain ⟨hzL, hzx, hxz⟩ := hM z hz
      have hI : G.IsIndepSet ({x, y, z} : Finset (Fin 19)) := by
        rw [coe_insert]
        apply (independent_pair_of_not_adj hyz).insert
        intro t ht _
        simp only [mem_coe, mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact ⟨hxy, fun h => hxy h.symm⟩
        · exact ⟨hxz, fun h => hxz h.symm⟩
      have hSize := hInd2 _ (insert_subset hx (insert_subset hyL (singleton_subset_iff.mpr hzL))) hI
      simp [hyx.symm, hzx.symm, hne] at hSize
    have hMC : M.card ≤ 3 := by
      by_contra! hB
      obtain ⟨Q, hQM, hQ⟩ := exists_subset_card_eq (show 4 ≤ M.card by omega)
      exact hG Q ⟨hCl.subset (coe_subset.mpr hQM), hQ⟩
    have hMC' : M.card = L.card - (1 + l x) := by
      change (L \ insert x (L.filter (G.Adj x))).card = _
      rw [card_sdiff_of_subset (insert_subset hx (filter_subset _ _)),
        card_insert_of_notMem (fun hy => G.irrefl (mem_filter.mp hy).2), Nat.add_comm 1]
    omega
  interval_cases hL : L.card
  · have hLD : L ⊆ D := fun x hx => by
      have h1 := hInternal x hx
      have h2 := hCross x hx
      have h3 := hDegreeSplit x
      have h4 := hLow x hx
      exact mem_filter.mpr ⟨hx, by omega⟩
    have := card_le_card hLD
    omega
  · have h := hPairCap (by omega) hCross
    omega
  · obtain ⟨T, hTU, hT⟩ := exists_subset_card_eq (show 3 ≤ U.card by omega)
    have hTL := hTU.trans hUSub
    have hTouch (x : Fin 19) (hx : x ∈ T) (y : Fin 19) (hy : y ∈ L) (hne : x ≠ y) : G.Adj x y := by
      by_contra hxy
      have h := hPair x y (hTL hx) hy hne hxy
      have h1 := hSmall x (hTU hx)
      have h2 := hCross y hy
      omega
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (L \ T).card by rw [card_sdiff_of_subset hTL, hL, hT]; decide)
    have hCl : G.IsClique (T : Set (Fin 19)) := fun x hx z hz hne => hTouch x hx z (hTL hz) hne
    exact hG _ ((show G.IsNClique 3 T from ⟨hCl, hT⟩).insert (fun x hx =>
      (hTouch x hx y (mem_sdiff.mp hy).1 (fun he => (mem_sdiff.mp hy).2 (he ▸ hx))).symm))
  · have hCl : G.IsClique (U : Set (Fin 19)) := by
      intro x hx y hy hne
      by_contra hxy
      have h := hPair x y (hUSub hx) (hUSub hy) hne hxy
      have h1 := hSmall x hx
      have h2 := hSmall y hy
      omega
    obtain ⟨Q, hQU, hQ⟩ := exists_subset_card_eq (show 4 ≤ U.card by omega)
    exact hG Q ⟨hCl.subset (coe_subset.mpr hQU), hQ⟩
  · have hUpper (x : Fin 19) (hx : x ∈ L) : p x ≤ 2 := by
      have h1 := hDegreeSplit x
      have h2 := hLow x hx
      have h3 := hInternalLower x hx
      omega
    have hExact (x : Fin 19) (hx : x ∈ L) : l x = 3 := by
      have h1 := hDegreeSplit x
      have h2 := hLow x hx
      have h3 := hInternalLower x hx
      by_contra! hne
      have hP : p x ≤ 1 := by omega
      have hAll : L.erase x ⊆ G.neighborFinset x := by
        intro y hy
        apply (G.mem_neighborFinset _ _).mpr
        by_contra hxy
        have hyL := mem_of_mem_erase hy
        have h := hPair x y hx hyL (mem_erase.mp hy).1.symm hxy
        have := hUpper y hyL
        omega
      have h := card_le_card hAll
      rw [card_erase_of_mem hx, hL, G.card_neighborFinset_eq_degree, h2] at h
      omega
    have h := sum_congr (rfl : L = L) hExact
    change (∑ x ∈ L, (L.filter (G.Adj x)).card) = ∑ _x ∈ L, (3 : Nat) at h
    rw [residue_internal_degree_sum, sum_const, smul_eq_mul, hL] at h
    omega
  · have hUpper (x : Fin 19) (hx : x ∈ L) : p x ≤ 1 := by
      have h1 := hDegreeSplit x
      have h2 := hLow x hx
      have h3 := hInternalLower x hx
      omega
    have h := hPairCap (by omega) hUpper
    omega

end Erdos151.Order67
