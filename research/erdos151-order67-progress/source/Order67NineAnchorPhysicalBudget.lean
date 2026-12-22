import Order67TenAnchorExtremeCosts
import Order67TenAnchorLinkCaps

/-! Physical residue and private-edge bounds for the nine-anchor profiles. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem local_anchor_packing_census (I : Finset (Fin 67)) :
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) +
      (∑ a ∈ I, (privateGroup (G := G) I a).card) =
        2 * (67 - I.card - (residue (G := G) I).card) := by
  let R := residue (G := G) I
  have hZero : ((univ \ I).filter fun x => bareContacts G I x = 0) = R := by
    ext x
    simp [R, mem_residue, ← card_bareSupport, card_eq_zero]
  have hOut : (univ \ I).card = 67 - I.card := by simp [card_sdiff]
  have hCovered := card_filter_add_card_filter_not (s := univ \ I) (fun x => bareContacts G I x = 0)
  rw [hZero, hOut] at hCovered
  change R.card + ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 67 - I.card at hCovered
  have hPacking := effective_sum_add_bare_private_count (G := G) I
  rw [← privateGroup_card_sum, show ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card =
    67 - I.card - R.card by omega] at hPacking
  exact hPacking

theorem nine_anchor_residue_independence_le_four {I J : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 9)
    (hJ : J ⊆ residue (G := G) I) (hInd : G.IsIndepSet J) : J.card ≤ 4 := by
  have h := local_anchor_residue_independent_budget hNo14 hI hJ hInd
  omega

theorem clique_free_independence_three_card_le_seventeen {n : Nat} {H : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} (hG : H.CliqueFree 4) (hSmall : ∀ J ⊆ T, H.IsIndepSet J → J.card ≤ 3) :
    T.card ≤ 17 := by
  classical
  let e : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin T.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := H.comap f
  have hClique : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f H).isContained
  have hCo : Bᶜ.CliqueFree 4 := by
    intro S hS
    have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hMapped : H.IsIndepSet (S.map f) := by
      intro x hx y hy hne hadj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hInd hi hj (fun he => hne (congrArg f he)) hadj
    have hWithin : S.map f ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    have h := hSmall _ hWithin hMapped
    rw [card_map, hS.2] at h
    omega
  exact residual_order_le_seventeen hClique hCo

open Classical in
/-- Each residual nonneighbor set has independence at most three, giving a
degree lower bound inside the nine-anchor residue. -/
theorem nine_anchor_residue_internal_degree {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 9)
    {x : Fin 67} (hx : x ∈ residue (G := G) I) :
    let R := residue (G := G) I
    R.card ≤ (R.filter (G.Adj x)).card + 18 := by
  let R := residue (G := G) I
  let S := R.filter fun y => y ≠ x ∧ ¬ G.Adj x y
  have hSmall (J : Finset (Fin 67)) (hJS : J ⊆ S) (hJ : G.IsIndepSet J) : J.card ≤ 3 := by
    have hSub : insert x J ⊆ R := insert_subset hx fun y hy => (mem_filter.mp (hJS hy)).1
    have hInd : G.IsIndepSet (insert x J : Finset (Fin 67)) :=
      indep_insert_of_misses hJ fun y hy => (mem_filter.mp (hJS hy)).2.2
    have hOut : x ∉ J := fun hxJ => (mem_filter.mp (hJS hxJ)).2.1 rfl
    have h := nine_anchor_residue_independence_le_four hNo14 hI hSize hSub hInd
    rw [card_insert_of_notMem hOut] at h
    omega
  have hSizeS := clique_free_independence_three_card_le_seventeen hG hSmall
  have hMiss : R.filter (fun y => ¬ G.Adj x y) = insert x S := by
    ext y
    by_cases hy : y = x
    · subst y
      simpa [S] using hx
    · simp [S, hy]
  have hOut : x ∉ S := fun h => (mem_filter.mp h).2.1 rfl
  have hSplit := card_filter_add_card_filter_not (s := R) (G.Adj x)
  rw [hMiss, card_insert_of_notMem hOut] at hSplit
  change R.card ≤ (R.filter (G.Adj x)).card + 18
  omega

open Classical in
/-- A residue of order at least thirty already exceeds the available degree
budget when ordinary links and unique fibers are counted. -/
theorem nine_anchor_residue_order_le_twenty_nine {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hSize : I.card = 9) :
    (residue (G := G) I).card ≤ 29 := by
  let R := residue (G := G) I
  change R.card ≤ 29
  by_contra! hLarge
  have hMin (x : Fin 67) (hx : x ∈ R) : 12 ≤ (R.filter (G.Adj x)).card := by
    have h := nine_anchor_residue_internal_degree hG hNo14 hI hSize hx
    change R.card ≤ (R.filter (G.Adj x)).card + 18 at h
    omega
  have hInternal := sum_le_sum hMin
  rw [sum_const, smul_eq_mul, Nat.mul_comm] at hInternal
  have hUnique : (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) ≤ 18 := by
    have h := sum_le_sum (fun a ha => ten_anchor_unique_le_two hG hLocal ha)
    rwa [sum_const, smul_eq_mul, hSize] at h
  have hOrd := (ordinary_residue_contacts hLocal).2
  have hDegree (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  change 2 * R.card ≤ (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
    ∑ a ∈ I, (ordinaryUnique (G := G) I R a).card at hOrd
  change (∑ x ∈ R, (R.filter (G.Adj x)).card) +
    (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
    (∑ a ∈ I, crossContacts (G := G) I R a) ≤ 13 * R.card at hBudget
  omega

/-- Baseline cross-edge costs for private groups of sizes zero through five. -/
def nineAnchorBaselineCross (z : Nat) : Nat → Nat
  | 2 => z - 17
  | 3 => z - 8
  | 4 => z - 3
  | 5 => max z (2 * z - 10)
  | _ => 0

open Classical in
theorem nine_anchor_actual_baseline_cross {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I) :
    let R := residue (G := G) I
    let P := privateGroup (G := G) I a
    P.card ≤ 5 ∧ nineAnchorBaselineCross R.card P.card ≤ crossContacts (G := G) I R a := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let cross := crossContacts (G := G) I R a
  have hIndep (J : Finset (Fin 67)) (hJ : J ⊆ T) (hInd : G.IsIndepSet J) :
      P.card + J.card ≤ 5 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJ hInd
    change P.card + J.card + I.card ≤ 14 at h
    omega
  have hPrivate : P.card ≤ 5 := by simpa using hIndep ∅ (empty_subset _) (by simp)
  have hTouch : R.card ≤ T.card + cross := ten_anchor_untouched_add_cross a
  change P.card ≤ 5 ∧ nineAnchorBaselineCross R.card P.card ≤ cross
  refine ⟨hPrivate, ?_⟩
  interval_cases hP : P.card <;> simp only [nineAnchorBaselineCross]
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · have hT := clique_free_independence_three_card_le_seventeen (T := T) hG
      (fun J hJ hInd => by have h := hIndep J hJ hInd; omega)
    omega
  · have hT := card_le_eight_of_independent_two (T := T) hG
      (fun J hJ hInd => by have h := hIndep J hJ hInd; omega)
    omega
  · have hT := card_le_three_of_independent_one (T := T) hG
      (fun J hJ hInd => by have h := hIndep J hJ hInd; omega)
    omega
  · obtain ⟨hFibers, hLow, hHigh⟩ := local_anchor_saturated_cross_ledger hG hNo14 hI ha
      (by change P.card + I.card = 14; omega)
    let fiber := fun p : Fin 67 => R.filter (fun x => P.filter (G.Adj x) = {p})
    have hSum : (∑ p ∈ P, (fiber p).card) ≤ 10 := by
      have h := sum_le_sum (s := P) (fun p hp => (hFibers p hp).2)
      rw [sum_const, smul_eq_mul, hP] at h
      exact h
    change R.card ≤ cross at hLow
    change 2 * R.card ≤ cross + ∑ p ∈ P, (fiber p).card at hHigh
    exact max_le hLow (by omega)

open Classical in
theorem nine_anchor_one_private_unique_cross {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hP : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    (residue (G := G) I).card - 22 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hCard, hBare, hRemain⟩ := local_anchor_untouched_unique_split hNo14 hI ha hx
  change T.card = W.card + B.card + 1 at hCard
  change P.card + B.card + I.card ≤ 14 at hBare
  have hW : W.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG (fun J hJ hInd => by
    have h := hRemain J hJ hInd
    change P.card + J.card + I.card ≤ 13 at h
    change P.card = 1 at hP
    omega)
  have hCost := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + _ at hCost
  change P.card = 1 at hP
  omega

end Erdos151.Order67
