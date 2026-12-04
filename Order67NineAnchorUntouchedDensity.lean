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
theorem nine_anchor_size_two_cross_of_untouched_density {z k floor minDeg limit : Nat}
    {G : SimpleGraph (Fin 67)} [DecidableRel G.Adj] {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) (ha : a ∈ I)
    (hOrder : (residue (G := G) I).card = z) (hK : k ≤ z)
    (hLimit : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card ≤ limit)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hMin : ∀ x ∈ residue (G := G) I, minDeg ≤ ((residue (G := G) I).filter (G.Adj x)).card)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj], B.CliqueFree 4 → Bᶜ.CliqueFree 4 →
      floor ≤ B.edgeFinset.card)
    (hGap : limit + fourCliqueFreeEdgeCap (z - k) < floor + (z - k) * minDeg) :
    z + 1 - k ≤ crossContacts (G := G) I (residue (G := G) I) a := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let cost := crossContacts (G := G) I R a
  change R.card = z at hOrder
  change P.card = 2 at hP
  change (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ limit at hLimit
  change z + 1 - k ≤ cost
  by_contra! hLow
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + cost at hSpend
  obtain ⟨Q, hQT, hQcard⟩ := exists_subset_card_eq (show k ≤ T.card by omega)
  have hQR : Q ⊆ R := fun x hx => (mem_tenAnchorUntouched.mp (hQT hx)).1
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ Q) (hJInd : G.IsIndepSet J) : J.card ≤ 3 := by
    have h := local_anchor_untouched_independent_budget hNo14 hI ha Subset.rfl (hJ.trans hQT) hJInd
    change P.card + J.card + I.card ≤ 14 at h
    omega
  have hQfloor := induced_four_four_edge_floor hG hQcard hInd hFloor
  let S := R \ Q
  have hS : S.card = z - k := by
    have h := card_sdiff_add_card_eq_card hQR
    change S.card + Q.card = R.card at h
    omega
  have hJoin : Q ∪ S = R := union_sdiff_of_subset hQR
  have hDis : Disjoint Q S := disjoint_left.mpr fun _ hq hs => (mem_sdiff.mp hs).2 hq
  have hOutsideDegree (x : Fin 67) (hx : x ∈ S) :
      minDeg ≤ (Q.filter (G.Adj x)).card + (S.filter (G.Adj x)).card := by
    have h := hMin x (mem_sdiff.mp hx).1
    change minDeg ≤ (R.filter (G.Adj x)).card at h
    rw [← hJoin, filter_union, card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))] at h
    exact h
  have hSum := sum_le_sum hOutsideDegree
  rw [sum_const, smul_eq_mul, hS, sum_add_distrib, residue_internal_degree_sum] at hSum
  have hFree : (G.induce (S : Set (Fin 67))).CliqueFree 4 := (cliqueFree_induce_iff G _ _).mpr
    (fun C _ hC => hG C hC)
  have hCap := CliqueFree.card_edgeFinset_le (r := 3) hFree
  dsimp only at hCap
  have hCard : Fintype.card (S : Set (Fin 67)) = z - k := (Fintype.card_coe S).trans hS
  rw [hCard] at hCap
  change (G.induce (S : Set (Fin 67))).edgeFinset.card ≤ fourCliqueFreeEdgeCap (z - k) at hCap
  have hPart := residue_induced_edge_partition (G := G) hQR
  change (G.induce (R : Set (Fin 67))).edgeFinset.card =
    (G.induce (Q : Set (Fin 67))).edgeFinset.card + (G.induce (S : Set (Fin 67))).edgeFinset.card +
      ∑ x ∈ S, (Q.filter (G.Adj x)).card at hPart
  omega

end Erdos151.Order67
