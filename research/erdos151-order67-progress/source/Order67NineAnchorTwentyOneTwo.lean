import Order67NineAnchorMiddlePhysical
import Order67NineAnchorSizeOnePairs
import Order67FourFiveSparseMiddleDensity
import Order67FourFiveDensityTwentyTwo
import Order67ResidualFourteenTripleCertificate
import Order67ResidualFifteenTripleCertificate
import Order67ResidualSixteenCheckedCached

/-! The order-21 and order-22 exclusions from sparse minimum-degree bounds. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem middle_size_one_cross {z k floor limit : Nat} {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (ha : a ∈ I) (hp : (privateGroup (G := G) I a).card = 1)
    (hOrder : (residue (G := G) I).card = z) (hOrderLow : 21 ≤ z) (hk : k + 5 = z)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ limit)
    (hMin : ∀ x ∈ residue (G := G) I, 6 ≤ ((residue (G := G) I).filter (G.Adj x)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → floor ≤ B.edgeFinset.card)
    (hGap : limit + fourCliqueFreeEdgeCap (z - k) < floor + (z - k) * 6) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤
      crossContacts (G := G) I (residue (G := G) I) a := by
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  change U.card ≤ _
  obtain ⟨_, hq, _⟩ := nine_anchor_conditioned_link_cap hG hNo14 hI hLocal hSize ha
  change U.card ≤ 2 at hq
  interval_cases h : U.card
  · exact Nat.zero_le _
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < U.card by omega)
    have hCost := nine_anchor_size_one_unique_cross_of_density hG hNo14 hI hSize ha hOrder hLimit hp hx
      hMin hFloor hGap
    omega
  · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < U.card by omega)
    have hCost := nine_anchor_size_one_two_uniques_cross hG hNo14 hI hLocal hSize ha hp hx hy hxy
    omega

open Classical in
theorem nine_anchor_twenty_one_effective_ge_51_of_sparse_degrees
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 21)
    (hSparseFive : ∀ (B : SimpleGraph (Fin 21)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → B.edgeFinset.card ≤ 76 → ∀ x, 5 ≤ B.degree x)
    (hSparseSix : ∀ (B : SimpleGraph (Fin 21)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → B.edgeFinset.card ≤ 74 → ∀ x, 6 ≤ B.degree x) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 50 := by omega
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
  let e := (G.induce (R : Set (Fin 67))).edgeFinset.card
  obtain ⟨hPack, hOrd, hBudget, hLink, hCross⟩ := nine_anchor_middle_budget_inputs hG hNo14 hI hLocal hSize hEff
  change R.card = 21 at hOrder
  have hCap := nine_anchor_middle_baseline_budget p q c hSize (Or.inl hOrder) hPack hOrd hBudget hLink hCross
  rw [if_pos hOrder] at hCap
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hMin := nine_anchor_physical_min_degree (I := I) iso
    (hSparseFive B hB hBc (iso.card_edgeFinset_eq.trans_le hCap))
  have hTwo (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 6 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 16) (floor := 60) (minDeg := 5) (limit := 76)
      hG hNo14 hI hSize ha hOrder (by decide) hCap hp hMin
      (fun _ _ => residual_sixteen_edges_ge_60) (by decide)
  have hCross21 (a : Fin 67) (ha : a ∈ I) : nineAnchorConditionedCross 21 (p a) (q a) ≤ c a := by
    have h := hCross a ha
    change nineAnchorConditionedCross R.card (p a) (q a) ≤ c a at h
    rwa [hOrder] at h
  change 2 * R.card ≤ ord + ∑ a ∈ I, q a at hOrd
  change 2 * e + ord + (∑ a ∈ I, c a) ≤ 13 * R.card at hBudget
  have hCap74 := nine_anchor_twenty_one_size_two_budget (e := e) (ord := ord) p q c hSize
    (by change 66 ≤ (∑ a ∈ I, p a) + 2 * R.card at hPack; omega)
    (by simpa only [hOrder] using hOrd) (by simpa only [hOrder] using hBudget) hLink hCross21 hTwo
  have hMinSix := nine_anchor_physical_min_degree (I := I) iso
    (hSparseSix B hB hBc (iso.card_edgeFinset_eq.trans_le hCap74))
  have hOne (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) : q a ≤ c a :=
    middle_size_one_cross (k := 16) (floor := 60) (limit := 74) hG hNo14 hI hLocal hSize ha hp
      hOrder (by decide) (by decide) hCap74 hMinSix (fun _ _ => residual_sixteen_edges_ge_60) (by decide)
  have hTight := nine_anchor_middle_strengthened_budget p q c hSize (show 20 ≤ R.card ∧ R.card ≤ 22 by omega)
    hPack hOrd hBudget hLink hCross hOne hTwo
  have hFloor := residual_twenty_one_edges_ge_72_of_fourteen_density hB hBc
    (fun B _ => residual_fourteen_edges_ge_41 (G := B))
  rw [iso.card_edgeFinset_eq] at hFloor
  change 72 ≤ e at hFloor
  simp [hOrder] at hTight
  omega

open Classical in
theorem nine_anchor_twenty_two_effective_ge_51_of_sparse_degrees
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 22)
    (hSparseSix : ∀ (B : SimpleGraph (Fin 22)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → B.edgeFinset.card ≤ 84 → ∀ x, 6 ≤ B.degree x) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 50 := by omega
  let R := residue (G := G) I
  let p (a : Fin 67) := (privateGroup (G := G) I a).card
  let q (a : Fin 67) := (ordinaryUnique (G := G) I R a).card
  let c (a : Fin 67) := crossContacts (G := G) I R a
  obtain ⟨hPack, hOrd, hBudget, hLink, hCross⟩ := nine_anchor_middle_budget_inputs hG hNo14 hI hLocal hSize hEff
  change R.card = 22 at hOrder
  have hCap := nine_anchor_middle_baseline_budget p q c hSize (Or.inr hOrder) hPack hOrd hBudget hLink hCross
  have hNot21 : R.card ≠ 21 := by omega
  rw [if_neg hNot21] at hCap
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hMin := nine_anchor_physical_min_degree (I := I) iso
    (hSparseSix B hB hBc (iso.card_edgeFinset_eq.trans_le hCap))
  have hTwo (a : Fin 67) (ha : a ∈ I) (hp : p a = 2) : 6 ≤ c a :=
    nine_anchor_size_two_cross_of_untouched_density (k := 17) (floor := 68) (minDeg := 6) (limit := 84)
      hG hNo14 hI hSize ha hOrder (by decide) hCap hp hMin
      (fun _ _ => four_four_seventeen_coarse_floor) (by decide)
  have hOne (a : Fin 67) (ha : a ∈ I) (hp : p a = 1) : q a ≤ c a :=
    middle_size_one_cross (k := 17) (floor := 68) (limit := 84) hG hNo14 hI hLocal hSize ha hp
      hOrder (by decide) (by decide) hCap hMin (fun _ _ => four_four_seventeen_coarse_floor) (by decide)
  have hTight := nine_anchor_middle_strengthened_budget p q c hSize (show 20 ≤ R.card ∧ R.card ≤ 22 by omega)
    hPack hOrd hBudget hLink hCross hOne hTwo
  have hFloor := residual_twenty_two_edges_ge_82_of_four_four_density hB hBc
    (fun _ _ => residual_fourteen_edges_ge_41) (fun _ _ => residual_fifteen_edges_ge_49)
  rw [iso.card_edgeFinset_eq] at hFloor
  simp [hOrder] at hTight
  omega

end Erdos151.Order67
