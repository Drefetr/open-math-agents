import Order67FourFiveFiveOutsideCut
import Order67NineAnchorMiddlePhysical
import Order67NineAnchorNineteenReduction
import Order67NineAnchorSizeOnePairs

/-! At effective sum at most 51, an order-19 residue has exactly 56 edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem nineteen_four_four_subset_bound {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj]
    {R T : Finset (Fin 67)} {k floor extra limit : Nat} (hG : G.CliqueFree 4)
    (hTR : T ⊆ R) (hInd : ∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 3)
    (hLimit : (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ limit)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      floor ≤ B.edgeFinset.card)
    (hCut : ∀ Q ⊆ R, Q.card = k → (G.induce (Q : Set (Fin 67))).edgeFinset.card + extra ≤
      (G.induce (R : Set (Fin 67))).edgeFinset.card)
    (hGap : limit < floor + extra) : T.card < k := by
  by_contra! hLarge
  obtain ⟨Q, hQT, hQ⟩ := exists_subset_card_eq hLarge
  have hEdges := induced_four_four_edge_floor hG hQ
    (fun J hJ => hInd J (hJ.trans hQT)) hFloor
  have h := hCut Q (hQT.trans hTR) hQ
  omega

private theorem nineteen_fifty_one_affine : ∀ (p : Fin 6) (q : Fin 3), p.val + q.val ≤ 5 →
    let p := p.val
    let q := q.val
    let c := nineAnchorConditionedCross 19 p q
    (17 * p + 3 * q ≤ 20 + 3 * max c (max (if p = 2 then 5 else 0) (if p = 1 ∧ q = 2 then 2 else 0))) ∧
    (16 * p + 3 * q ≤ 16 + 3 * max c (max (if p = 1 then q else 0) (if p = 2 then 6 + q else 0))) := by
  decide +kernel

open Classical in
theorem nine_anchor_nineteen_effective_fifty_one_edges_eq_56 {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 19)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 56 := by
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let edges := (G.induce (R : Set (Fin 67))).edgeFinset.card
  obtain ⟨hPack, hOrd, hBudget, hLink, hCross⟩ :=
    nine_anchor_middle_budget_inputs_of_cap hG hNo14 hI hLocal hSize hEff
  change R.card = 19 at hOrder
  change 116 ≤ 51 + (∑ a ∈ I, p a) + 2 * R.card at hPack
  change 2 * R.card ≤ ord + ∑ a ∈ I, q a at hOrd
  change 2 * edges + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  rw [hOrder] at hPack hOrd hBudget
  have hCross19 (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 19 (p a) (q a) ≤ c a := by
    have h := hCross a ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  have hOccupied (a : Fin 67) (ha : a ∈ I) : p a + q a ≤ 5 ∧ q a ≤ 2 := hLink a ha
  have hAffine (a : Fin 67) (ha : a ∈ I) :=
    nineteen_fifty_one_affine ⟨p a, by have h := (hOccupied a ha).1; omega⟩
      ⟨q a, by have h := (hOccupied a ha).2; omega⟩ (hOccupied a ha).1
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have h61 := (nine_anchor_actual_nineteen_edge_cap_and_floor hG hNo14 hI hLocal hSize hOrder hEff).1
  have hMin4 := nine_anchor_physical_min_degree (I := I) iso
    (four_five_nineteen_min_degree_at_61 hB hBc (iso.card_edgeFinset_eq.trans_le h61))
  have hRInd : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4 :=
    fun _ => nine_anchor_residue_independence_le_four hNo14 hI hSize
  have hTSub (a : Fin 67) : tenAnchorUntouched G I (privateGroup (G := G) I a) ⊆ R :=
    fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hTInd (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) :
      ∀ J ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a), G.IsIndepSet J → J.card ≤ 3 := by
    intro J hJ hJI
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJ hJI
    change p a + J.card + I.card ≤ 14 at h
    omega
  have hFive (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 5 ≤ c a := by
    have hSmall := nineteen_four_four_subset_bound (floor := 50) (extra := 12) hG
      (hTSub a) (hTInd a ha hp) h61 (fun _ _ => residual_fifteen_edges_ge_50)
      (fun Q hQR hQ => four_five_four_outside_edge_floor_of_min_four hG hQR (by omega)
        (by rw [card_sdiff_of_subset hQR, hOrder, hQ]) hRInd hMin4) (by decide)
    have h := ten_anchor_untouched_add_cross (G := G) (I := I) a
    change R.card ≤ _ + c a at h
    omega
  have hOnePair (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) (hq : q a = 2) : 2 ≤ c a := by
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < q a by omega)
    have h := nine_anchor_size_one_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
    rw [hOrder] at h
    exact h
  have hFirst (a : Fin 67) (ha : a ∈ I) : 17 * p a + 3 * q a ≤ 20 + 3 * c a := by
    refine (hAffine a ha).1.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le (hCross19 a ha) (max_le ?_ ?_))) _)
    · split
      · exact hFive a ha ‹p a = 2›
      · exact Nat.zero_le _
    · split
      · exact hOnePair a ha ‹p a = 1 ∧ q a = 2›.1 ‹p a = 1 ∧ q a = 2›.2
      · exact Nat.zero_le _
  have hSum := sum_le_sum hFirst
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum
  have h58 : edges ≤ 58 := by omega
  have hMin5 := nine_anchor_physical_min_degree (I := I) iso
    (four_five_nineteen_sparse_min_degree hB hBc (iso.card_edgeFinset_eq.trans_le h58))
  have hSmall14 {T : Finset (Fin 67)} (hTR : T ⊆ R)
      (hInd : ∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 3) : T.card < 14 := by
    refine nineteen_four_four_subset_bound (floor := 41) (extra := 19) hG hTR hInd h58
      (fun _ _ => residual_fourteen_edges_ge_41) ?_ (by decide)
    intro Q hQR hQ
    have h := four_five_five_outside_edge_floor_of_min_five hG hQR (by omega)
      (by rw [card_sdiff_of_subset hQR, hOrder, hQ]) hRInd hMin5
    rw [hQ] at h
    exact h
  have hTwo (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 6 + q a ≤ c a := by
    have hq := (hLink a ha).2
    change q a ≤ 2 at hq
    interval_cases hq' : q a
    · have hSmall := hSmall14 (hTSub a) (hTInd a ha hp)
      have h := ten_anchor_untouched_add_cross (G := G) (I := I) a
      change R.card ≤ _ + c a at h
      omega
    · have h := hCross19 a ha
      rw [hp, hq'] at h
      exact h
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < q a by omega)
      have h := nine_anchor_size_two_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
      change R.card - 10 ≤ c a at h
      rw [hOrder] at h
      omega
  have hOne (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) : q a ≤ c a := by
    have hq := (hLink a ha).2
    change q a ≤ 2 at hq
    interval_cases hq' : q a
    · exact Nat.zero_le _
    · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < q a by omega)
      let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
      let B := T.filter (Bare G x)
      let W := T \ insert x B
      obtain ⟨hT, hB, hRemain⟩ := local_anchor_untouched_unique_split hNo14 hI ha hx
      change T.card = W.card + B.card + 1 at hT
      change p a + B.card + I.card ≤ 14 at hB
      have hSmall := hSmall14 (sdiff_subset.trans (hTSub a) : W ⊆ R) (by
        intro J hJ hJI
        have h := hRemain J hJ hJI
        change p a + J.card + I.card ≤ 13 at h
        omega)
      change W.card < 14 at hSmall
      have h := ten_anchor_untouched_add_cross (G := G) (I := I) a
      change R.card ≤ T.card + c a at h
      omega
    · exact hOnePair a ha hp hq'
  have hSecond (a : Fin 67) (ha : a ∈ I) : 16 * p a + 3 * q a ≤ 16 + 3 * c a := by
    refine (hAffine a ha).2.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (max_le (hCross19 a ha) (max_le ?_ ?_))) _)
    · split
      · exact hOne a ha ‹p a = 1›
      · exact Nat.zero_le _
    · split
      · exact hTwo a ha ‹p a = 2›
      · exact Nat.zero_le _
  have hSum' := sum_le_sum hSecond
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, hSize] at hSum'
  have hFloor : 56 ≤ edges := (residual_nineteen_edges_ge_56 hB hBc).trans_eq iso.card_edgeFinset_eq
  change edges = 56
  omega

end Erdos151.Order67
