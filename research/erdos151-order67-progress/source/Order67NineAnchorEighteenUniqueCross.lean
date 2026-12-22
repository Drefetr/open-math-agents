import Order67FourFiveFourOutsideCut
import Order67NineAnchorUntouchedDensity
import Order67ResidualFourteenTripleCertificate

/-! A unique neighbor of a one-private anchor needs a crossing at the 50-edge cap. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem independent_four_cross_thirteen {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {R P Q : Finset (Fin n)} (hG : G.CliqueFree 4)
    (hInd : ∀ J ⊆ R, G.IsIndepSet J → J.card ≤ 4)
    (hPR : P ⊆ R) (hQR : Q ⊆ R) (hDis : Disjoint P Q)
    (hP : P.card = 4) (hQ : Q.card = 13) (hPI : G.IsIndepSet P) :
    14 ≤ ∑ x ∈ P, (Q.filter (G.Adj x)).card := by
  let w (x : Fin n) := (P.filter (G.Adj x)).card
  have hTouch (x : Fin n) (hx : x ∈ Q) : 1 ≤ w x := by
    by_contra! hNone
    have hPEmpty : P.filter (G.Adj x) = ∅ := card_eq_zero.mp (by omega : w x = 0)
    have hNot {y : Fin n} (hy : y ∈ P) : ¬ G.Adj x y := fun h => by
      have hm := mem_filter.mpr ⟨hy, h⟩
      rw [hPEmpty] at hm
      exact notMem_empty _ hm
    have hIP : G.IsIndepSet (insert x P : Finset (Fin n)) := by
      rw [coe_insert]
      apply hPI.insert
      intro y hy _
      exact ⟨hNot hy, fun h => hNot hy h.symm⟩
    have hSize := hInd (insert x P) (insert_subset (hQR hx) hPR) hIP
    rw [card_insert_of_notMem (fun hp => disjoint_left.mp hDis hp hx), hP] at hSize
    omega
  have hTotal := sum_induced_cross_contacts_comm Q P (G := G)
  change (∑ x ∈ P, (Q.filter (G.Adj x)).card) = ∑ x ∈ Q, w x at hTotal
  by_contra! hSmall
  have hLow := sum_le_sum (s := Q) hTouch
  have hExact : (∑ _x ∈ Q, (1 : Nat)) = ∑ x ∈ Q, w x := by
    rw [sum_const, smul_eq_mul, hQ, mul_one] at hLow ⊢
    omega
  have hOne (x : Fin n) (hx : x ∈ Q) : w x = 1 :=
    ((sum_eq_sum_iff_of_le hTouch).mp hExact x hx).symm
  have hClass (b : Fin n) (hb : b ∈ P) : (Q.filter (G.Adj b)).card ≤ 3 := by
    have hClique : G.IsClique (Q.filter (G.Adj b) : Set (Fin n)) := by
      intro x hx y hy hne
      have hx' := mem_filter.mp (show x ∈ Q.filter (G.Adj b) from hx)
      have hy' := mem_filter.mp (show y ∈ Q.filter (G.Adj b) from hy)
      have hMiss {u : Fin n} (hu : u ∈ Q) (hbu : G.Adj b u)
          {z : Fin n} (hz : z ∈ P.erase b) : ¬ G.Adj u z := by
        intro huz
        have hTwo := one_lt_card.mpr ⟨b, mem_filter.mpr ⟨hb, hbu.symm⟩, z,
          mem_filter.mpr ⟨(mem_erase.mp hz).2, huz⟩, (mem_erase.mp hz).1.symm⟩
        change 1 < w u at hTwo
        rw [hOne u hu] at hTwo
        omega
      by_contra hxy
      let U := P.erase b ∪ {x, y}
      have hUP : U ⊆ R := union_subset (erase_subset _ _ |>.trans hPR)
        (insert_subset (hQR hx'.1) (singleton_subset_iff.mpr (hQR hy'.1)))
      have hUInd : G.IsIndepSet U := by
        intro u hu v hv huv hadj
        change u ∈ P.erase b ∪ ({x, y} : Finset (Fin n)) at hu
        change v ∈ P.erase b ∪ ({x, y} : Finset (Fin n)) at hv
        rcases mem_union.mp hu with huP | huPair <;> rcases mem_union.mp hv with hvP | hvPair
        · exact hPI (mem_of_mem_erase huP) (mem_of_mem_erase hvP) huv hadj
        · simp only [mem_insert, mem_singleton] at hvPair
          rcases hvPair with rfl | rfl
          · exact hMiss hx'.1 hx'.2 huP hadj.symm
          · exact hMiss hy'.1 hy'.2 huP hadj.symm
        · simp only [mem_insert, mem_singleton] at huPair
          rcases huPair with rfl | rfl
          · exact hMiss hx'.1 hx'.2 hvP hadj
          · exact hMiss hy'.1 hy'.2 hvP hadj
        · exact independent_pair_of_not_adj hxy huPair hvPair huv hadj
      have hSep : Disjoint (P.erase b) ({x, y} : Finset (Fin n)) := disjoint_left.mpr fun u hu hv => by
        apply disjoint_left.mp hDis (mem_of_mem_erase hu)
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hx'.1
        · exact hy'.1
      have hCard : U.card = 5 := by
        rw [card_union_of_disjoint hSep, card_erase_of_mem hb, hP, show ({x, y} : Finset (Fin n)).card = 2 by simp [hne]]
      have h := hInd U hUP hUInd
      omega
    by_contra! hLarge
    obtain ⟨C, hC, hSize⟩ := exists_subset_card_eq (show 4 ≤ (Q.filter (G.Adj b)).card by omega)
    exact hG C ⟨hClique.subset (coe_subset.mpr hC), hSize⟩
  have hBound := sum_le_sum hClass
  rw [sum_const, smul_eq_mul, hP] at hBound
  rw [sum_const, smul_eq_mul, hQ, mul_one] at hExact
  omega

open Classical in
theorem nine_anchor_eighteen_size_one_unique_cross_pos {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj]
    {I : Finset (Fin 67)} {a x : Fin 67} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = 18)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ 50)
    (hMin : ∀ y ∈ residue (G := G) I, 4 ≤ ((residue (G := G) I).filter (G.Adj y)).card)
    (hP : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    1 ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hTR : T ⊆ R := fun _ ht => (mem_tenAnchorUntouched.mp ht).1
  have hWR : W ⊆ R := sdiff_subset.trans hTR
  have hxT : x ∈ T := ten_anchor_unique_is_untouched hx
  obtain ⟨hSplit, hBare, hRemaining⟩ := local_anchor_untouched_unique_split hNo14 hI ha hx
  change T.card = W.card + B.card + 1 at hSplit
  change _ + B.card + I.card ≤ 14 at hBare
  have hWInd (J : Finset (Fin 67)) (hj : J ⊆ W) (hi : G.IsIndepSet J) : J.card ≤ 3 := by
    have h := hRemaining J hj hi
    omega
  have hSmall := four_four_subset_card_lt_of_degree_budget (k := 14) (floor := 41) (minDeg := 4)
    hG hWR hOrder hLimit hWInd hMin (fun _ _ => residual_fourteen_edges_ge_41) (by decide)
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 18 at hOrder
  change 1 ≤ crossContacts (G := G) I R a
  by_contra! hZero
  have hW : W.card = 13 := by
    have hCard := card_le_card hTR
    omega
  have hB : B.card = 4 := by omega
  let U := R \ W
  have hBU : B ⊆ U := fun y hy => mem_sdiff.mpr
    ⟨hTR (mem_filter.mp hy).1, fun hyW => (mem_sdiff.mp hyW).2 (mem_insert_of_mem hy)⟩
  have hxU : x ∈ U := mem_sdiff.mpr ⟨hTR hxT, fun hxW => (mem_sdiff.mp hxW).2 (mem_insert_self _ _)⟩
  have hSep : Disjoint B W := disjoint_left.mpr fun _ hy hyW => (mem_sdiff.mp (hBU hy)).2 hyW
  have hWEdges := induced_four_four_edge_floor hG hW hWInd (fun _ _ => residual_thirteen_edges_ge_33)
  have hBCut := independent_four_cross_thirteen hG (fun _ => nine_anchor_residue_independence_le_four hNo14 hI hSize)
    (hBU.trans sdiff_subset) hWR hSep hB hW (bareNeighbors_independent G T x)
  have hCross := (sum_le_sum_of_subset_of_nonneg hBU
    (f := fun y => (W.filter (G.Adj y)).card) (fun _ _ _ => Nat.zero_le _))
  have hUEdges : 4 ≤ (G.induce (U : Set (Fin 67))).edgeFinset.card := by
    have hSub : B ⊆ U.filter (G.Adj x) := fun y hy => mem_filter.mpr ⟨hBU hy, (mem_filter.mp hy).2.1⟩
    have h := card_le_card hSub
    have hd := (G.induce (U : Set (Fin 67))).degree_le_card_edgeFinset ⟨x, hxU⟩
    rw [induced_degree_eq_card_filter] at hd
    change (U.filter (G.Adj x)).card ≤ (G.induce (U : Set (Fin 67))).edgeFinset.card at hd
    omega
  have hPart := residue_induced_edge_partition (G := G) hWR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card =
    (G.induce (W : Set (Fin 67))).edgeFinset.card + (G.induce (U : Set (Fin 67))).edgeFinset.card +
      ∑ y ∈ U, (W.filter (G.Adj y)).card at hPart
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 50 at hLimit
  omega

end Erdos151.Order67
