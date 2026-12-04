import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Two exact five-vertex supports force degree two in the ambient core. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem support_degree_two_saturated
    {n : Nat} {G : SimpleGraph (Fin n)} (W S T : Finset (Fin n)) (x : Fin n)
    (hInd : G.IsIndepSet S) (hT : T ⊆ W) (hxS : x ∈ S)
    (hDegree : (W.filter (G.Adj x)).card ≤ 2)
    (hCross : 2 ≤ (T.filter (G.Adj x)).card) :
    W.filter (G.Adj x) = (T \ S).filter (G.Adj x) := by
  have hEq : T.filter (G.Adj x) = (T \ S).filter (G.Adj x) := by
    ext y
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hyT, hxy⟩
      exact ⟨⟨hyT, fun hyS => hInd hxS hyS hxy.ne hxy⟩, hxy⟩
    · rintro ⟨⟨hyT, _⟩, hxy⟩
      exact ⟨hyT, hxy⟩
  have hSub : (T \ S).filter (G.Adj x) ⊆ W.filter (G.Adj x) := by
    intro y hy
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hT (mem_sdiff.mp hy).1, hxy⟩
  have hLower : 2 ≤ ((T \ S).filter (G.Adj x)).card := by rw [← hEq]; exact hCross
  symm
  apply eq_of_subset_of_card_le hSub
  omega

open Classical in
/-- The graph-theoretic part of the two-support argument. The intersection
bound is explicit; no support size, ambient width, or distinctness premise is
needed once both directed saturation identities are available. -/
theorem two_exact_supports_degree_two_of_inter_card_le_three
    {n : Nat} {G : SimpleGraph (Fin n)}
    (W S T : Finset (Fin n))
    (hSSub : S ⊆ W)
    (hInter : (S ∩ T).card ≤ 3)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hDegree : ∀ x ∈ S ∪ T, (W.filter (G.Adj x)).card = 2)
    (hCrossS : ∀ x ∈ W \ S, (S.filter (G.Adj x)).card = 2)
    (hBSat : ∀ x ∈ S \ T, W.filter (G.Adj x) = (T \ S).filter (G.Adj x))
    (hCSat : ∀ x ∈ T \ S, W.filter (G.Adj x) = (S \ T).filter (G.Adj x)) :
    ∀ x ∈ W, (W.filter (G.Adj x)).card = 2 := by
  let A := S ∩ T
  let B := S \ T
  let C := T \ S
  let D := W \ (S ∪ T)
  have hDNeighA (x : Fin n) (hxD : x ∈ D) :
      S.filter (G.Adj x) = A.filter (G.Adj x) := by
    have hxW := (mem_sdiff.mp hxD).1
    have hxNot := (mem_sdiff.mp hxD).2
    change S.filter (G.Adj x) = (S ∩ T).filter (G.Adj x)
    ext y
    simp only [mem_filter, mem_inter]
    constructor
    · rintro ⟨hyS, hxy⟩
      refine ⟨⟨hyS, ?_⟩, hxy⟩
      by_contra hyT
      have hyB : y ∈ B := mem_sdiff.mpr ⟨hyS, hyT⟩
      have hxNeighbor : x ∈ W.filter (G.Adj y) :=
        mem_filter.mpr ⟨hxW, hxy.symm⟩
      rw [hBSat y hyB] at hxNeighbor
      exact hxNot (mem_union_right S (mem_sdiff.mp (mem_filter.mp hxNeighbor).1).1)
    · rintro ⟨⟨hyS, _⟩, hxy⟩
      exact ⟨hyS, hxy⟩
  have hTwoA (x : Fin n) (hxD : x ∈ D) : (A.filter (G.Adj x)).card = 2 := by
    have hx := mem_sdiff.mp hxD
    have hxS : x ∈ W \ S :=
      mem_sdiff.mpr ⟨hx.1, fun h => hx.2 (mem_union_left T h)⟩
    have h := hCrossS x hxS
    rw [hDNeighA x hxD] at h
    exact h
  have hACard : A.card ≤ 3 := by simpa [A] using hInter
  have hDIndependent : G.IsIndepSet D := by
    intro x hx y hy hxyNe hxy
    let X := A.filter (G.Adj x)
    let Y := A.filter (G.Adj y)
    have hX : X.card = 2 := hTwoA x hx
    have hY : Y.card = 2 := hTwoA y hy
    have hXY : (X ∩ Y).Nonempty := by
      by_contra hEmpty
      have hDisj : Disjoint X Y := disjoint_left.mpr (by
        intro z hzX hzY
        exact hEmpty ⟨z, mem_inter.mpr ⟨hzX, hzY⟩⟩)
      have hSub : X ∪ Y ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
      have hBound := card_le_card hSub
      rw [card_union_of_disjoint hDisj] at hBound
      omega
    obtain ⟨z, hz⟩ := hXY
    have hxz := (mem_filter.mp (mem_inter.mp hz).1).2
    have hyz := (mem_filter.mp (mem_inter.mp hz).2).2
    exact hTriangle x y z hxy hyz hxz
  intro x hxW
  by_cases hxST : x ∈ S ∪ T
  · exact hDegree x hxST
  · have hxD : x ∈ D := mem_sdiff.mpr ⟨hxW, hxST⟩
    have hSubset : W.filter (G.Adj x) ⊆ A.filter (G.Adj x) := by
      intro y hy
      obtain ⟨hyW, hxy⟩ := mem_filter.mp hy
      have hyD : y ∉ D := fun hyD => hDIndependent hxD hyD hxy.ne hxy
      have hyUnion : y ∈ S ∪ T := by
        by_contra hh
        exact hyD (mem_sdiff.mpr ⟨hyW, hh⟩)
      have hyS : y ∈ S := by
        rcases mem_union.mp hyUnion with hs | ht
        · exact hs
        · by_contra hs
          have hyC : y ∈ C := mem_sdiff.mpr ⟨ht, hs⟩
          have hxNeighbor : x ∈ W.filter (G.Adj y) :=
            mem_filter.mpr ⟨hxW, hxy.symm⟩
          rw [hCSat y hyC] at hxNeighbor
          exact hxST (mem_union_left T (mem_sdiff.mp (mem_filter.mp hxNeighbor).1).1)
      have hyT : y ∈ T := by
        by_contra ht
        have hyB : y ∈ B := mem_sdiff.mpr ⟨hyS, ht⟩
        have hxNeighbor : x ∈ W.filter (G.Adj y) :=
          mem_filter.mpr ⟨hxW, hxy.symm⟩
        rw [hBSat y hyB] at hxNeighbor
        exact hxST (mem_union_right S (mem_sdiff.mp (mem_filter.mp hxNeighbor).1).1)
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyS, hyT⟩, hxy⟩
    have hReverse : A.filter (G.Adj x) ⊆ W.filter (G.Adj x) := by
      intro y hy
      exact mem_filter.mpr
        ⟨hSSub (mem_inter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩
    have hEqual := Subset.antisymm hSubset hReverse
    rw [hEqual]
    have hxS : x ∈ W \ S :=
      mem_sdiff.mpr ⟨hxW, fun hs => hxST (mem_union_left T hs)⟩
    have h := hCrossS x hxS
    rw [hDNeighA x hxD] at h
    exact h

open Classical in
/-- Two distinct independent five-subsets of a finite set, with
degree two at chosen vertices and exactly two contacts at omitted vertices,
force every vertex of the ten-set to have degree two within it. -/
theorem two_exact_five_supports_degree_two
    {n : Nat} {G : SimpleGraph (Fin n)}
    (W S T : Finset (Fin n))
    (hSCard : S.card = 5) (hTCard : T.card = 5)
    (hSSub : S ⊆ W) (hTSub : T ⊆ W) (hNe : S ≠ T)
    (hSInd : G.IsIndepSet S) (hTInd : G.IsIndepSet T)
    (hTriangle : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hDegree : ∀ x ∈ S ∪ T, (W.filter (G.Adj x)).card = 2)
    (hCrossS : ∀ x ∈ W \ S, (S.filter (G.Adj x)).card = 2)
    (hCrossT : ∀ x ∈ W \ T, (T.filter (G.Adj x)).card = 2) :
    ∀ x ∈ W, (W.filter (G.Adj x)).card = 2 := by
  let A := S ∩ T
  let B := S \ T
  let C := T \ S
  let D := W \ (S ∪ T)
  have hBSub : B ⊆ W := fun _ hx => hSSub (mem_sdiff.mp hx).1
  have hCSub : C ⊆ W := fun _ hx => hTSub (mem_sdiff.mp hx).1
  have hBNon : B.Nonempty := by
    by_contra hh
    have hSub : S ⊆ T := by
      intro x hx
      by_contra hNot
      exact hh ⟨x, mem_sdiff.mpr ⟨hx, hNot⟩⟩
    exact hNe (eq_of_subset_of_card_le hSub (by omega))
  have hCNon : C.Nonempty := by
    by_contra hh
    have hSub : T ⊆ S := by
      intro x hx
      by_contra hNot
      exact hh ⟨x, mem_sdiff.mpr ⟨hx, hNot⟩⟩
    exact hNe (eq_of_subset_of_card_le hSub (by omega)).symm
  have hBSat (x : Fin n) (hx : x ∈ B) :
      W.filter (G.Adj x) = C.filter (G.Adj x) := by
    obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx
    apply support_degree_two_saturated W S T x hSInd hTSub hxS
    · exact (hDegree x (mem_union_left _ hxS)).le
    · exact (hCrossT x (mem_sdiff.mpr ⟨hBSub hx, hxT⟩)).ge
  have hCSat (x : Fin n) (hx : x ∈ C) :
      W.filter (G.Adj x) = B.filter (G.Adj x) := by
    obtain ⟨hxT, hxS⟩ := mem_sdiff.mp hx
    apply support_degree_two_saturated W T S x hTInd hSSub hxT
    · exact (hDegree x (mem_union_right _ hxT)).le
    · exact (hCrossS x (mem_sdiff.mpr ⟨hCSub hx, hxS⟩)).ge
  have hBCard : 2 ≤ B.card := by
    obtain ⟨x, hx⟩ := hCNon
    have h := hDegree x (mem_union_right S (mem_sdiff.mp hx).1)
    rw [hCSat x hx] at h
    have hh := card_le_card (filter_subset (G.Adj x) B)
    omega
  have hACard : A.card ≤ 3 := by
    have h := card_inter_add_card_sdiff S T
    change A.card + B.card = S.card at h
    omega
  exact two_exact_supports_degree_two_of_inter_card_le_three W S T hSSub hACard hTriangle hDegree hCrossS hBSat hCSat

end Erdos151.Order67
