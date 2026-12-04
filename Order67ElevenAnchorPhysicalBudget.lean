import Order67TenAnchorResidueBudget

/-! Physical profile identities for an independent local eleven-set. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- Every private group of an independent eleven-set has at most three vertices. -/
theorem eleven_anchor_private_size_le_three {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) {a : Fin 67} (ha : a ∈ I) :
    (privateGroup (G := G) I a).card ≤ 3 := by
  have h := bare_private_card_le hNo14 hI ha (privateGroup_disjoint_anchors I a)
    (fun p hp => ⟨privateGroup_bare hp, fun j hj => privateGroup_pair_compatible j hj p hp⟩)
  rw [hSize] at h
  exact h

open Classical in
/-- At most eight vertices can miss all bare contacts to an independent eleven-set. -/
theorem eleven_anchor_residue_size_le_eight {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) : (residue (G := G) I).card ≤ 8 := by
  apply bare_residual_card_le_eight_of_independent_eleven hG hNo14 hI hSize
  · exact disjoint_left.mpr (fun _ hi hr => (mem_residue.mp hr).1 hi)
  · intro a ha x hx hbare
    apply residue_misses_anchors hx a ha
    exact ⟨hbare.1.symm, fun ⟨w, hwx, hwa⟩ => hbare.2 ⟨w, hwa, hwx⟩⟩

/-- An independent residual set can extend the eleven anchors by at most two. -/
theorem eleven_anchor_residue_independent_bound {G : SimpleGraph (Fin 67)}
    {I J : Finset (Fin 67)} (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hJ : J ⊆ residue (G := G) I) (hInd : G.IsIndepSet J) : J.card ≤ 2 := by
  have hSafe := safe_union_of_independent hI hInd (G := G) (fun a ha x hx h =>
    residue_misses_anchors (hJ hx) a ha ⟨h.1.symm, fun ⟨z, hzx, hza⟩ => h.2 ⟨z, hza, hzx⟩⟩)
  have hDis : Disjoint I J := disjoint_left.mpr fun _ hx hy => (mem_residue.mp (hJ hy)).1 hx
  have h := hNo14 _ hSafe
  rw [card_union_of_disjoint hDis, hSize] at h
  omega

open Classical in
/-- The effective count and private-group census sum to twice the number of
covered outsiders. -/
theorem eleven_anchor_effective_profile_identity {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hSize : I.card = 11) :
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) +
      (∑ a ∈ I, (privateGroup (G := G) I a).card) =
        2 * (56 - (residue (G := G) I).card) := by
  let R := residue (G := G) I
  have hZero : ((univ \ I).filter fun x => bareContacts G I x = 0) = R := by
    ext x
    simp [R, mem_residue, ← card_bareSupport, card_eq_zero]
  have hOut : (univ \ I).card = 56 := by simp [card_sdiff, hSize]
  have hCovered := card_filter_add_card_filter_not (s := univ \ I) (fun x => bareContacts G I x = 0)
  rw [hZero, hOut] at hCovered
  change R.card + ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card = 56 at hCovered
  have hPacking := effective_sum_add_bare_private_count (G := G) I
  rw [← privateGroup_card_sum, show ((univ \ I).filter fun x => bareContacts G I x ≠ 0).card =
    56 - R.card by omega] at hPacking
  exact hPacking

open Classical in
/-- The actual residue satisfies the degree and ordinary-contact budgets used
by the finite profile search. -/
theorem eleven_anchor_physical_degree_and_ordinary_budget {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hLocal : OrdinaryLocal G I) :
    let R := residue (G := G) I
    let ord := ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card
    R.card ≤ ord ∧
      2 * R.card ≤ ord + ∑ a ∈ I, (ordinaryUnique (G := G) I R a).card ∧
      2 * (G.induce (R : Set (Fin 67))).edgeFinset.card + ord +
        (∑ a ∈ I, crossContacts (G := G) I R a) ≤ 13 * R.card := by
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hOrd := ordinary_residue_contacts hLocal
  have hBudget := residue_degree_budget_counting (I := I) hDegree
  dsimp only at hOrd hBudget ⊢
  rw [residue_internal_degree_sum] at hBudget
  exact ⟨hOrd.1, hOrd.2, hBudget⟩

open Classical in
/-- The degree of each residual vertex pays for its internal, ordinary-anchor,
and private-group contacts separately. -/
theorem eleven_anchor_residue_pointwise_degree {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (x : Fin 67) :
    let R := residue (G := G) I
    (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
      (∑ a ∈ I, ((privateGroup (G := G) I a).filter (G.Adj x)).card) ≤ G.degree x := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I
  let Q := I.biUnion P
  have hIR : Disjoint I R := Finset.disjoint_left.mpr fun _ hi hr => (mem_residue.mp hr).1 hi
  have hIQ : Disjoint I Q := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hz
    exact Finset.disjoint_left.mp (privateGroup_disjoint_anchors I a) hy ha
  have hRQ : Disjoint R Q := by
    apply Finset.disjoint_left.mpr
    intro y hy hz
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hz
    exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hy ha
  have hI : I.filter (G.Adj x) = ordinaryNeighbors (G := G) I x := by
    ext y
    simp [mem_ordinaryNeighbors]
  have hQ : (Q.filter (G.Adj x)).card = ∑ a ∈ I, ((P a).filter (G.Adj x)).card := by
    rw [show Q = I.biUnion P by rfl, filter_biUnion]
    exact card_biUnion fun a _ b _ hab =>
      (privateGroup_disjoint (G := G) hab).mono (filter_subset _ _) (filter_subset _ _)
  let T := ((R ∪ I) ∪ Q).filter (G.Adj x)
  have hSub : T ⊆ G.neighborFinset x :=
    fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
  have hCard : T.card = (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
      (∑ a ∈ I, ((P a).filter (G.Adj x)).card) := by
    have hBothQ : Disjoint (R ∪ I) Q := Finset.disjoint_union_left.mpr ⟨hRQ, hIQ⟩
    rw [show T = ((R ∪ I) ∪ Q).filter (G.Adj x) by rfl, filter_union,
      card_union_of_disjoint (hBothQ.mono (filter_subset _ _) (filter_subset _ _)),
      filter_union, card_union_of_disjoint (hIR.symm.mono (filter_subset _ _) (filter_subset _ _)),
      hI, hQ]
  change (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
    (∑ a ∈ I, ((P a).filter (G.Adj x)).card) ≤ G.degree x
  rw [← hCard, ← G.card_neighborFinset_eq_degree]
  exact card_le_card hSub

open Classical in
/-- The pointwise contact ledger has the ambient degree cap thirteen. -/
theorem eleven_anchor_residue_pointwise_cap {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (x : Fin 67) :
    let R := residue (G := G) I
    (R.filter (G.Adj x)).card + (ordinaryNeighbors (G := G) I x).card +
      (∑ a ∈ I, ((privateGroup (G := G) I a).filter (G.Adj x)).card) ≤ 13 := by
  have h := eleven_anchor_residue_pointwise_degree (G := G) (I := I) x
  have hd : G.degree x ≤ 13 := by
    simpa using hNo14 (G.neighborFinset x) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG x)
  exact h.trans hd

end Erdos151.Order67
