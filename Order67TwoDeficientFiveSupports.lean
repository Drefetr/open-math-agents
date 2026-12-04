import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! Two nearly saturated five-vertex supports with distinct deficient mates. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem deficient_support_saturated
    {n : Nat} {G : SimpleGraph (Fin n)}
    (W S T : Finset (Fin n)) (x : Fin n)
    (hSInd : G.IsIndepSet S) (hTSub : T ⊆ W) (hxS : x ∈ S)
    (hDegree : (W.filter (G.Adj x)).card = (T.filter (G.Adj x)).card) :
    W.filter (G.Adj x) = (T \ S).filter (G.Adj x) := by
  have hEq : T.filter (G.Adj x) = (T \ S).filter (G.Adj x) := by
    ext y
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hyT, hxy⟩
      exact ⟨⟨hyT, fun hyS => hSInd hxS hyS hxy.ne hxy⟩, hxy⟩
    · rintro ⟨⟨hyT, _⟩, hxy⟩
      exact ⟨hyT, hxy⟩
  have hSub : (T \ S).filter (G.Adj x) ⊆ W.filter (G.Adj x) := by
    intro y hy
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hTSub (mem_sdiff.mp hy).1, hxy⟩
  have hCard : ((T \ S).filter (G.Adj x)).card = (W.filter (G.Adj x)).card := by
    rw [← hEq]
    exact hDegree.symm
  exact (eq_of_subset_of_card_le hSub hCard.symm.le).symm

open Classical in
theorem two_deficient_five_supports_degree_le_two
    {n : Nat} {G : SimpleGraph (Fin n)}
    (W S T : Finset (Fin n)) (a b : Fin n)
    (hSSub : S ⊆ W) (hTSub : T ⊆ W)
    (hSInd : G.IsIndepSet S) (hTInd : G.IsIndepSet T)
    (hTriangle : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (ha : a ∈ S \ T) (hb : b ∈ T \ S)
    (hInter : (S ∩ T).card ≤ 3)
    (hDegreeA : (W.filter (G.Adj a)).card = 1)
    (hDegreeB : (W.filter (G.Adj b)).card = 1)
    (hDegreeOther : ∀ x ∈ S ∪ T, x ≠ a → x ≠ b →
      (W.filter (G.Adj x)).card = 2)
    (hCrossS : ∀ x ∈ W \ S,
      (S.filter (G.Adj x)).card = if x = b then 1 else 2)
    (hCrossT : ∀ x ∈ W \ T,
      (T.filter (G.Adj x)).card = if x = a then 1 else 2) :
    ∀ x ∈ W, (W.filter (G.Adj x)).card ≤ 2 := by
  let A := S ∩ T
  let B := S \ T
  let C := T \ S
  let D := W \ (S ∪ T)
  have hBSub : B ⊆ W := fun _ hx => hSSub (mem_sdiff.mp hx).1
  have hCSub : C ⊆ W := fun _ hx => hTSub (mem_sdiff.mp hx).1
  have hBSat (x : Fin n) (hx : x ∈ B) :
      W.filter (G.Adj x) = C.filter (G.Adj x) := by
    obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx
    have hxW := hSSub hxS
    have hDegree : (W.filter (G.Adj x)).card = (T.filter (G.Adj x)).card := by
      have hc := hCrossT x (mem_sdiff.mpr ⟨hxW, hxT⟩)
      by_cases hxa : x = a
      · rw [if_pos hxa] at hc
        subst x
        exact hDegreeA.trans hc.symm
      · have hxb : x ≠ b := by
          intro heq
          subst x
          exact hxT (mem_sdiff.mp hb).1
        rw [if_neg hxa] at hc
        have hd := hDegreeOther x (mem_union_left _ hxS) hxa hxb
        rw [hd]
        exact hc.symm
    exact deficient_support_saturated W S T x hSInd hTSub hxS hDegree
  have hCSat (x : Fin n) (hx : x ∈ C) :
      W.filter (G.Adj x) = B.filter (G.Adj x) := by
    obtain ⟨hxT, hxS⟩ := mem_sdiff.mp hx
    have hxW := hTSub hxT
    have hDegree : (W.filter (G.Adj x)).card = (S.filter (G.Adj x)).card := by
      have hc := hCrossS x (mem_sdiff.mpr ⟨hxW, hxS⟩)
      by_cases hxb : x = b
      · rw [if_pos hxb] at hc
        subst x
        exact hDegreeB.trans hc.symm
      · have hxa : x ≠ a := by
          intro heq
          subst x
          exact hxS (mem_sdiff.mp ha).1
        rw [if_neg hxb] at hc
        have hd := hDegreeOther x (mem_union_right _ hxT) hxa hxb
        rw [hd]
        exact hc.symm
    exact deficient_support_saturated W T S x hTInd hSSub hxT hDegree
  have hDNeighS (x : Fin n) (hxD : x ∈ D) :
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
  have hDNeighT (x : Fin n) (hxD : x ∈ D) :
      T.filter (G.Adj x) = A.filter (G.Adj x) := by
    have hxW := (mem_sdiff.mp hxD).1
    have hxNot := (mem_sdiff.mp hxD).2
    change T.filter (G.Adj x) = (S ∩ T).filter (G.Adj x)
    ext y
    simp only [mem_filter, mem_inter]
    constructor
    · rintro ⟨hyT, hxy⟩
      refine ⟨⟨?_, hyT⟩, hxy⟩
      by_contra hyS
      have hyC : y ∈ C := mem_sdiff.mpr ⟨hyT, hyS⟩
      have hxNeighbor : x ∈ W.filter (G.Adj y) :=
        mem_filter.mpr ⟨hxW, hxy.symm⟩
      rw [hCSat y hyC] at hxNeighbor
      exact hxNot (mem_union_left T (mem_sdiff.mp (mem_filter.mp hxNeighbor).1).1)
    · rintro ⟨⟨hyS, hyT⟩, hxy⟩
      exact ⟨hyT, hxy⟩
  have hTwoA (x : Fin n) (hxD : x ∈ D) : (A.filter (G.Adj x)).card = 2 := by
    have hx := mem_sdiff.mp hxD
    have hxS : x ∈ W \ S := mem_sdiff.mpr ⟨hx.1, fun h => hx.2 (mem_union_left T h)⟩
    have h := hCrossS x hxS
    have hxb : x ≠ b := by
      intro heq
      subst x
      exact hx.2 (mem_union_right S (mem_sdiff.mp hb).1)
    rw [if_neg hxb] at h
    rw [hDNeighS x hxD] at h
    exact h
  have hAcard : A.card ≤ 3 := by simpa [A] using hInter
  have hDIndependent : G.IsIndepSet D := by
    intro x hx y hy hxyNe hxy
    let X := A.filter (G.Adj x)
    let Y := A.filter (G.Adj y)
    have hX : X.card = 2 := hTwoA x hx
    have hY : Y.card = 2 := hTwoA y hy
    have hXY : (X ∩ Y).Nonempty := by
      by_contra hEmpty
      have hDisj : Disjoint X Y := Finset.disjoint_left.mpr (by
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
  · by_cases hxa : x = a
    · subst x
      rw [hDegreeA]
      omega
    · by_cases hxb : x = b
      · subst x
        rw [hDegreeB]
        omega
      · exact (hDegreeOther x hxST hxa hxb).le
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
      exact mem_filter.mpr ⟨hSSub (mem_inter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩
    have hEqual := Subset.antisymm hSubset hReverse
    rw [hEqual]
    exact (hTwoA x hxD).le

end Erdos151.Order67
