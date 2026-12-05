import Order67ElevenAnchorPhysicalBudget
import Order67TenAnchorCross
import Order67TenAnchorLinkCaps

/-! Ordinary independence is at least nine in an order-67 counterexample. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

namespace IndependenceNine

variable {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}

open Classical in
private noncomputable abbrev contacts (G : SimpleGraph (Fin 67)) (I : Finset (Fin 67)) (v : Fin 67) :=
  (I.filter (G.Adj v)).card

private theorem local_of_maximum (hI : G.IsIndepSet I) (hSize : I.card = G.indepNum) :
    OrdinaryLocal G I := by
  classical
  by_contra hNot
  obtain ⟨J, hJ, hJSize, _⟩ := exists_ordinary_enlargement hI hNot
  have hBound := hJ.card_le_indepNum
  omega

open Classical in
private theorem local_budget (hG : G.CliqueFree 4) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hDegree : ∀ v, G.degree v ≤ 13) :
    134 + (∑ v ∈ I, (13 - G.degree v)) +
      (∑ v ∈ univ \ I, (contacts G I v - 2)) ≤ 17 * I.card := by
  have hCount := ordinary_private_card_add_degree_sum hI hLocal.1
  have hPrivate := ordinary_private_budget_of_local (P := ∅) hG hLocal (empty_subset _)
    (by simp)
  have hSum : (∑ v ∈ I, G.degree v) + (∑ v ∈ I, (13 - G.degree v)) = 13 * I.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ I, (13 : Nat) := sum_congr rfl fun v _ => Nat.add_sub_of_le (hDegree v)
      _ = _ := by simp [Nat.mul_comm]
  have hSize : I.card ≤ 67 := by simpa using card_le_univ I
  simp only [card_empty, add_zero] at hPrivate
  change (∑ v ∈ I, G.degree v) +
      ((univ \ I).filter (fun v => contacts G I v = 1)).card =
    2 * (67 - I.card) + ∑ v ∈ univ \ I, (contacts G I v - 2) at hCount
  change ((univ \ I).filter (fun v => contacts G I v = 1)).card ≤ 2 * I.card at hPrivate
  omega

open Classical in
private theorem neighbor_independent_le_six (hG : G.CliqueFree 4)
    (hDegree : ∀ v, G.degree v ≤ 13) (hAlpha : G.indepNum = 8)
    {v : Fin 67} {A : Finset (Fin 67)} (hA : A ⊆ G.neighborFinset v)
    (hInd : G.IsIndepSet A) : A.card ≤ 6 := by
  by_contra! hLarge
  obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (show 7 ≤ A.card by omega)
  have hBInd := hInd.mono (coe_subset.mpr hBA)
  have hNot : ¬ OrdinaryLocal G B := by
    intro hLocal
    have h := local_budget hG hBInd hLocal hDegree
    rw [hB] at h
    omega
  obtain ⟨J, hJ, hJCount, hLoss⟩ := exists_ordinary_enlargement hBInd hNot
  have hJ8 : J.card = 8 := by omega
  have hJLocal := local_of_maximum hJ (hJ8.trans hAlpha.symm)
  have hBCount := card_sdiff_add_card_inter B J
  have hKept : 6 ≤ (B ∩ J).card := by omega
  have hSub : B ∩ J ⊆ J.filter (G.Adj v) := by
    intro x hx
    obtain ⟨hxB, hxJ⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hxJ, (G.mem_neighborFinset v x).mp (hA (hBA hxB))⟩
  have hContacts : 6 ≤ contacts G J v := hKept.trans (card_le_card hSub)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B ∩ J).card by omega)
  obtain ⟨hxJ, hvx⟩ := mem_filter.mp (hSub hx)
  have hvJ : v ∉ J := fun h => hJ h hxJ hvx.ne hvx
  have hOut : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _, hvJ⟩
  have hExcess := single_le_sum (f := fun x => contacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hOut
  have hLedger := local_budget hG hJ hJLocal hDegree
  rw [hJ8] at hLedger
  omega

open Classical in
private theorem neighbor_triangle_free (hG : G.CliqueFree 4) {v : Fin 67}
    {W : Finset (Fin 67)} (hW : W ⊆ G.neighborFinset v) :
    G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
  intro S hSW hTri
  exact hG _ (hTri.insert (a := v) fun x hx => (G.mem_neighborFinset v x).mp (hW (hSW hx)))

private theorem indep_union_of_misses {A B : Finset (Fin 67)}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (hMiss : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y) : G.IsIndepSet (A ∪ B : Finset (Fin 67)) := by
  intro x hx y hy hne hxy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hA hx hy hne hxy
  · exact hMiss x hx y hy hxy
  · exact hMiss y hy x hx hxy.symm
  · exact hB hx hy hne hxy

open Classical in
private theorem bare_bounds (hG : G.CliqueFree 4) {v : Fin 67}
    (hWidth : ∀ A ⊆ G.neighborFinset v, G.IsIndepSet A → A.card ≤ 6) :
    (12 ≤ G.degree v → bareDegree G v ≤ 2) ∧ (11 ≤ G.degree v → bareDegree G v ≤ 3) := by
  let N := G.neighborFinset v
  let B := (univ : Finset (Fin 67)).filter (Bare G v)
  have hB : B ⊆ N := fun x hx => (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2.1
  have hD : N.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hCut {b : Nat} (hb : b ≤ B.card) :
      ∃ A ⊆ N, A.card = b ∧ ∀ J ⊆ N \ A, G.IsIndepSet J → b + J.card ≤ 6 := by
    obtain ⟨A, hAB, hA⟩ := exists_subset_card_eq hb
    have hAN := hAB.trans hB
    have hAInd := (bareNeighbors_independent G univ v).mono (coe_subset.mpr hAB)
    refine ⟨A, hAN, hA, ?_⟩
    intro J hJ hInd
    have hUnion : G.IsIndepSet (A ∪ J : Finset (Fin 67)) := indep_union_of_misses hAInd hInd
      (fun x hx y hy hadj =>
        (mem_filter.mp (hAB hx)).2.2
          ⟨y, ((G.mem_neighborFinset v y).mp (mem_sdiff.mp (hJ hy)).1).symm, hadj.symm⟩)
    have hDis : Disjoint A J := Finset.disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hJ hy)).2 hx
    have hSmall := hWidth (A ∪ J) (union_subset hAN (hJ.trans sdiff_subset)) hUnion
    rwa [card_union_of_disjoint hDis, hA] at hSmall
  constructor
  · intro hDegree
    by_contra! hBare
    obtain ⟨A, hAN, hA, hCap⟩ := hCut (b := 3) (by change 3 ≤ bareDegree G v; omega)
    have hTri := neighbor_triangle_free (v := v) hG (sdiff_subset : N \ A ⊆ N)
    have hSmall := triangleFree_independentThree_card_le_eight (G := G) hTri (fun J hJ hInd => by
      have h := hCap J hJ hInd
      omega)
    rw [card_sdiff_of_subset hAN, hA, hD] at hSmall
    omega
  · intro hDegree
    by_contra! hBare
    obtain ⟨A, hAN, hA, hCap⟩ := hCut (b := 4) (by change 4 ≤ bareDegree G v; omega)
    have hTri := neighbor_triangle_free (v := v) hG (sdiff_subset : N \ A ⊆ N)
    have hSmall := triangleFree_independentTwo_card_le_five (G := G) hTri (fun J hJ hInd => by
      have h := hCap J hJ hInd
      omega)
    rw [card_sdiff_of_subset hAN, hA, hD] at hSmall
    omega

open Classical in
private theorem bare_sum_at_eight (hG : G.CliqueFree 4) (hDegree : ∀ v, G.degree v ≤ 13)
    (hSize : I.card = 8) (hAlpha : G.indepNum = 8) (hI : G.IsIndepSet I) :
    (∑ v ∈ I, bareDegree G v) ≤ 17 := by
  have hLocal := local_of_maximum hI (hSize.trans hAlpha.symm)
  have hBudget := local_budget hG hI hLocal hDegree
  rw [hSize] at hBudget
  have bound (v : Fin 67) (hv : v ∈ I) :
      2 * bareDegree G v ≤ 4 + (13 - G.degree v) := by
    have hDef := single_le_sum (f := fun x => 13 - G.degree x) (fun _ _ => Nat.zero_le _) hv
    have hvDegree : 11 ≤ G.degree v := by omega
    have hCases := bare_bounds (v := v) hG (fun _ hSub hInd =>
      neighbor_independent_le_six hG hDegree hAlpha hSub hInd)
    by_cases hHigh : 12 ≤ G.degree v
    · have h := hCases.1 hHigh
      omega
    · have h := hCases.2 hvDegree
      omega
  have hSum := sum_le_sum (s := I) (fun v hv => bound v hv)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hSize] at hSum
  omega

open Classical in
private theorem residue_size_of_bare_sum (hI : G.IsIndepSet I) (hSize : I.card = 8)
    (hSum : (∑ x ∈ I, bareDegree G x) ≤ 17) :
    42 ≤ (residue (G := G) I).card := by
  let O := univ \ I
  let C := O.filter fun x => bareContacts G I x ≠ 0
  have hR : O.filter (fun x => bareContacts G I x = 0) = residue (G := G) I := by
    ext x
    simp [O, mem_residue, ← card_bareSupport]
  have hOut : O.card = 59 := by simp [O, card_sdiff, hSize]
  have hPart := card_filter_add_card_filter_not (s := O) (fun x => bareContacts G I x = 0)
  rw [hR, hOut] at hPart
  change (residue (G := G) I).card + C.card = 59 at hPart
  have hC : C.card ≤ ∑ x ∈ O, bareContacts G I x := by
    have hOnC : C.card ≤ ∑ x ∈ C, bareContacts G I x := by
      simpa using sum_le_sum (s := C) (f := fun _ => (1 : Nat))
        (fun x hx => Nat.pos_of_ne_zero (mem_filter.mp hx).2)
    exact hOnC.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  rw [bareDegree_sum_eq_outside_contacts hI] at hSum
  change (∑ x ∈ O, bareContacts G I x) ≤ 17 at hSum
  omega

open Classical in
private theorem residue_independence_le_five (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 8) :
    ∀ J ⊆ residue (G := G) I, G.IsIndepSet J → J.card ≤ 5 := by
  intro J hJ hInd
  have hDis : Disjoint I J := Finset.disjoint_left.mpr (fun x hxI hxJ => (mem_residue.mp (hJ hxJ)).1 hxI)
  have hSafe := safe_union_of_independent hI hInd (fun x hx y hy hb =>
    residue_misses_anchors (hJ hy) x hx ⟨hb.1.symm, fun ⟨w, hwy, hwx⟩ => hb.2 ⟨w, hwx, hwy⟩⟩)
  have h := hNo14 _ hSafe
  rw [card_union_of_disjoint hDis, hSize] at h
  omega

open Classical in
/-- A graph and its complement cannot both be K₄-free on eighteen vertices.
Both links at a vertex would be triangle-free, each of order at most eight. -/
private theorem four_four_card_le_seventeen (hG : G.CliqueFree 4)
    {W : Finset (Fin 67)} (hSmall : ∀ S ⊆ W, G.IsIndepSet S → S.card ≤ 3) : W.card ≤ 17 := by
  by_contra! hLarge
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < W.card by omega)
  let A := W.filter (G.Adj v)
  let B := W.filter (Gᶜ.Adj v)
  have hAN : A ⊆ G.neighborFinset v := fun x hx =>
    (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2
  have hA := triangleFree_independentThree_card_le_eight (G := G) (neighbor_triangle_free hG hAN)
    (fun S hS hInd => hSmall S (hS.trans (filter_subset _ _)) hInd)
  have hBTri : Gᶜ.CliqueFreeOn (B : Set (Fin 67)) 3 := by
    intro S hSB hTri
    have hFour := hTri.insert (a := v) (fun x hx => (mem_filter.mp (hSB hx)).2)
    have hSub : insert v S ⊆ W := insert_subset hv (fun x hx => (mem_filter.mp (hSB hx)).1)
    have hInd : G.IsIndepSet (insert v S : Finset (Fin 67)) := by
      simpa only [isClique_compl] using hFour.1
    have h := hSmall _ hSub hInd
    have hCount := hFour.2
    omega
  have hBcap (S : Finset (Fin 67)) (_ : S ⊆ B) (hS : Gᶜ.IsIndepSet S) : S.card ≤ 3 := by
    by_contra! hLarge'
    obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq (show 4 ≤ S.card by omega)
    have hClique : G.IsClique (S : Set (Fin 67)) := by
      simpa only [isIndepSet_compl] using hS
    exact hG T ⟨hClique.subset (coe_subset.mpr hTS), hT⟩
  have hB := triangleFree_independentThree_card_le_eight (G := Gᶜ) hBTri hBcap
  have hCover : W.erase v ⊆ A ∪ B := by
    intro x hx
    obtain ⟨hne, hxW⟩ := mem_erase.mp hx
    by_cases h : G.Adj v x
    · exact mem_union_left _ (mem_filter.mpr ⟨hxW, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hxW, (G.compl_adj v x).mpr ⟨hne.symm, h⟩⟩)
  have hCount := (card_le_card hCover).trans (card_union_le A B)
  rw [card_erase_of_mem hv] at hCount
  omega

open Classical in
private theorem residue_too_large (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 8)
    (hResidue : 42 ≤ (residue (G := G) I).card) : False := by
  let R := residue (G := G) I
  change 42 ≤ R.card at hResidue
  let F := (univ \ I).filter fun v => contacts G I v = 1
  have hF : F.card ≤ 16 := by
    have h := ordinary_private_budget_of_local (P := ∅) hG hLocal (empty_subset _) (by simp)
    simpa [F, contacts, hSize] using h
  have abundant (W : Finset (Fin 67)) (hW : W ⊆ R) (hWide : 16 < W.card) :
      ∃ v ∈ W, 2 ≤ contacts G I v := by
    obtain ⟨v, hv, hvF⟩ := exists_mem_notMem_of_card_lt_card (hF.trans_lt hWide)
    have hvOut := (mem_residue.mp (hW hv)).1
    have hNotOne : contacts G I v ≠ 1 := fun h =>
      hvF (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hvOut⟩, h⟩)
    obtain ⟨a, ha, hva⟩ := hLocal.1 v hvOut
    have hPos : 0 < contacts G I v := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hva⟩⟩
    exact ⟨v, hv, by omega⟩
  have degree (v : Fin 67) (hv : 2 ≤ contacts G I v) : (R.filter (G.Adj v)).card ≤ 11 := by
    have hEq : I.filter (G.Adj v) = ordinaryNeighbors (G := G) I v := by
      ext x
      simp only [mem_filter, mem_ordinaryNeighbors]
    have h := eleven_anchor_residue_pointwise_cap (I := I) hG hNo14 v
    change (R.filter (G.Adj v)).card + (ordinaryNeighbors (G := G) I v).card +
      (∑ a ∈ I, ((privateGroup (G := G) I a).filter (G.Adj v)).card) ≤ 13 at h
    change 2 ≤ (I.filter (G.Adj v)).card at hv
    rw [hEq] at hv
    omega
  obtain ⟨v, hvR, hv⟩ := abundant R Subset.rfl (by omega)
  let U := R.erase v \ R.filter (G.Adj v)
  have hCardU : 30 ≤ U.card := by
    have h := card_sdiff_add_card_inter (R.erase v) (R.filter (G.Adj v))
    have hInter := card_le_card (inter_subset_right :
      R.erase v ∩ R.filter (G.Adj v) ⊆ R.filter (G.Adj v))
    rw [card_erase_of_mem hvR] at h
    change U.card + (R.erase v ∩ R.filter (G.Adj v)).card = R.card - 1 at h
    have hDeg := degree v hv
    omega
  have hUR : U ⊆ R := sdiff_subset.trans (erase_subset _ _)
  obtain ⟨w, hwU, hw⟩ := abundant U hUR (by omega)
  let T := U.erase w \ R.filter (G.Adj w)
  have hCardT : 18 ≤ T.card := by
    have h := card_sdiff_add_card_inter (U.erase w) (R.filter (G.Adj w))
    have hInter := card_le_card (inter_subset_right :
      U.erase w ∩ R.filter (G.Adj w) ⊆ R.filter (G.Adj w))
    rw [card_erase_of_mem hwU] at h
    change T.card + (U.erase w ∩ R.filter (G.Adj w)).card = U.card - 1 at h
    have hDeg := degree w hw
    omega
  have hTU : T ⊆ U := sdiff_subset.trans (erase_subset _ _)
  have hVMiss (x : Fin 67) (hx : x ∈ U) : x ≠ v ∧ ¬ G.Adj v x :=
    ⟨ne_of_mem_erase (mem_sdiff.mp hx).1,
      fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hUR hx, h⟩)⟩
  have hWMiss (x : Fin 67) (hx : x ∈ T) : x ≠ w ∧ ¬ G.Adj w x :=
    ⟨ne_of_mem_erase (mem_sdiff.mp hx).1,
      fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hUR (hTU hx), h⟩)⟩
  have hSmall (S : Finset (Fin 67)) (hS : S ⊆ T) (hInd : G.IsIndepSet S) : S.card ≤ 3 := by
    have hEnlarge := indep_insert_of_misses
      (indep_insert_of_misses hInd (fun x hx => (hWMiss x (hS hx)).2))
      (x := v) (by
        intro x hx
        rcases mem_insert.mp hx with he | hx
        · rw [he]
          exact (hVMiss w hwU).2
        · exact (hVMiss x (hTU (hS hx))).2)
    have hSub : insert v (insert w S) ⊆ R :=
      insert_subset hvR (insert_subset (hUR hwU) (hS.trans (hTU.trans hUR)))
    have hBound := residue_independence_le_five hNo14 hI hSize _ hSub hEnlarge
    have hwS : w ∉ S := fun h => (hWMiss w (hS h)).1 rfl
    have hvS : v ∉ insert w S := by
      intro h
      rcases mem_insert.mp h with h | h
      · exact (hVMiss w hwU).1 h.symm
      · exact (hVMiss v (hTU (hS h))).1 rfl
    rw [card_insert_of_notMem hvS, card_insert_of_notMem hwS] at hBound
    omega
  have hT := four_four_card_le_seventeen hG hSmall
  omega

end IndependenceNine

open Classical in
/-- An order-67 K₄-free graph without a safe fourteen-set has an ordinary
independent nine-set. -/
theorem indepNum_ge_nine_of_no_safe_fourteen
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) : 9 ≤ G.indepNum := by
  by_contra! hSmall
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  obtain ⟨I, hIMax⟩ := G.exists_isNIndepSet_indepNum
  have hI := hIMax.isIndepSet
  have hSize := hIMax.card_eq
  have hLocal := IndependenceNine.local_of_maximum hI hSize
  have hBudget := IndependenceNine.local_budget hG hI hLocal hDegree
  have hEight : I.card = 8 := by omega
  have hAlpha : G.indepNum = 8 := by omega
  have hBare := IndependenceNine.bare_sum_at_eight hG hDegree hEight hAlpha hI
  exact IndependenceNine.residue_too_large hG hNo14 hI hLocal hEight
    (IndependenceNine.residue_size_of_bare_sum hI hEight hBare)

#print axioms indepNum_ge_nine_of_no_safe_fourteen

end Erdos151.Order67
