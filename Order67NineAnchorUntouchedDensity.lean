import Order67NineAnchorPhysicalBudget
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Convert an untouched-set density bound into a lower bound on cross contacts. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem induced_four_four_edge_floor {n k floor : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hG : G.CliqueFree 4)
    {Q : Finset (Fin n)} (hQ : Q.card = k)
    (hInd : ∀ J ⊆ Q, G.IsIndepSet J → J.card ≤ 3)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      floor ≤ B.edgeFinset.card) : floor ≤ (G.induce (Q : Set (Fin n))).edgeFinset.card := by
  let C := G.induce (Q : Set (Fin n))
  let e : Fin k ≃ Q := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hQ)).symm
  let f : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := C.comap e
  have hCl : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hCo : Bᶜ.CliqueFree 4 := by
    intro U hU
    have hIndB : B.IsIndepSet U := by simpa only [isClique_compl] using hU.1
    have hSub : U.map f ⊆ Q := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact (e i).property
    have hMap : G.IsIndepSet (U.map f) := by
      intro x hx y hy hne hAdj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hIndB hi hj (fun h => hne (congrArg f h)) hAdj
    have h := hInd (U.map f) hSub hMap
    rw [card_map, hU.2] at h
    omega
  exact (hFloor B hCl hCo).trans_eq (Iso.comap e C).card_edgeFinset_eq

/-- The Turán edge cap for a four-clique-free graph of the given order. -/
def fourCliqueFreeEdgeCap (n : Nat) : Nat :=
  (n ^ 2 - (n % 3) ^ 2) * 2 / 6 + (n % 3).choose 2

open Classical in
/-- A sparse induced graph cannot have a large subset of independence at most three. -/
theorem four_four_subset_card_lt_of_degree_budget {n z k floor minDeg limit : Nat}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {R T : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hTR : T ⊆ R) (hOrder : R.card = z)
    (hLimit : (G.induce (R : Set (Fin n))).edgeFinset.card ≤ limit)
    (hInd : ∀ J ⊆ T, G.IsIndepSet J → J.card ≤ 3)
    (hMin : ∀ x ∈ R, minDeg ≤ (R.filter (G.Adj x)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      floor ≤ B.edgeFinset.card)
    (hGap : limit + fourCliqueFreeEdgeCap (z - k) < floor + (z - k) * minDeg) :
    T.card < k := by
  by_contra! hLarge
  obtain ⟨Q, hQT, hQcard⟩ := exists_subset_card_eq hLarge
  have hQR := hQT.trans hTR
  have hQfloor := induced_four_four_edge_floor hG hQcard (fun J hJ => hInd J (hJ.trans hQT)) hFloor
  let S := R \ Q
  have hS : S.card = z - k := by
    have h := card_sdiff_add_card_eq_card hQR
    change S.card + Q.card = R.card at h
    omega
  have hJoin : Q ∪ S = R := union_sdiff_of_subset hQR
  have hDis : Disjoint Q S := disjoint_left.mpr fun _ hq hs => (mem_sdiff.mp hs).2 hq
  have hOutsideDegree (x : Fin n) (hx : x ∈ S) :
      minDeg ≤ (Q.filter (G.Adj x)).card + (S.filter (G.Adj x)).card := by
    have h := hMin x (mem_sdiff.mp hx).1
    change minDeg ≤ (R.filter (G.Adj x)).card at h
    rw [← hJoin, filter_union, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))] at h
    exact h
  have hSum := sum_le_sum hOutsideDegree
  rw [sum_const, smul_eq_mul, hS, sum_add_distrib, residue_internal_degree_sum] at hSum
  have hFree : (G.induce (S : Set (Fin n))).CliqueFree 4 := (cliqueFree_induce_iff G _ _).mpr
    (fun C _ hC => hG C hC)
  have hCap := CliqueFree.card_edgeFinset_le (r := 3) hFree
  dsimp only at hCap
  have hCard : Fintype.card (S : Set (Fin n)) = z - k := (Fintype.card_coe S).trans hS
  rw [hCard] at hCap
  change (G.induce (S : Set (Fin n))).edgeFinset.card ≤ fourCliqueFreeEdgeCap (z - k) at hCap
  have hPart := residue_induced_edge_partition (G := G) hQR
  change (G.induce (R : Set (Fin n))).edgeFinset.card =
    (G.induce (Q : Set (Fin n))).edgeFinset.card + (G.induce (S : Set (Fin n))).edgeFinset.card +
      ∑ x ∈ S, (Q.filter (G.Adj x)).card at hPart
  omega

open Classical in
theorem nine_anchor_size_two_cross_of_untouched_density {z k floor minDeg limit : Nat}
    {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj] {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = z) (_hK : k ≤ z)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ limit)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hMin : ∀ x ∈ residue (G := G) I, minDeg ≤ ((residue (G := G) I).filter (G.Adj x)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      floor ≤ B.edgeFinset.card)
    (hGap : limit + fourCliqueFreeEdgeCap (z - k) < floor + (z - k) * minDeg) :
    z + 1 - k ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hSub : T ⊆ residue (G := G) I := fun _ hx => (mem_tenAnchorUntouched.mp hx).1
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ T) (hJInd : G.IsIndepSet J) : J.card ≤ 3 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl hJ hJInd
    omega
  have hSmall := four_four_subset_card_lt_of_degree_budget hG hSub hOrder hLimit hInd hMin hFloor hGap
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + _ at hSpend
  omega

open Classical in
/-- Density limits the untouched vertices that may be added to a unique vertex. -/
theorem nine_anchor_size_one_unique_cross_of_density {z k floor minDeg limit : Nat}
    {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj] {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = z)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ limit)
    (hP : (privateGroup (G := G) I a).card = 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hMin : ∀ y ∈ residue (G := G) I, minDeg ≤ ((residue (G := G) I).filter (G.Adj y)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      floor ≤ B.edgeFinset.card)
    (hGap : limit + fourCliqueFreeEdgeCap (z - k) < floor + (z - k) * minDeg) :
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
  have hSmall := four_four_subset_card_lt_of_degree_budget hG hSub hOrder hLimit hInd hMin hFloor hGap
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change (residue (G := G) I).card ≤ T.card + _ at hSpend
  omega

end Erdos151.Order67
