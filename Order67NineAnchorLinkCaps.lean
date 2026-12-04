import Order67RamseyThreeSix

/-! Ordinary-link caps at a local independent nine-set. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

private theorem triangle_free_independence_five_card_le_seventeen {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 5) : W.card ≤ 17 := by
  classical
  by_contra! hLarge
  obtain ⟨T, hTW, hSize⟩ := exists_subset_card_eq (show 18 ≤ W.card by omega)
  let e : Fin 18 ≃ T := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hSize)).symm
  let f : Fin 18 ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap f
  have hTri : B.CliqueFree 3 := by
    intro S hS
    have hMapped := hS.map.mono (map_comap_le f G)
    apply hTriangle ?_ hMapped
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hTW (e i).property
  apply ramseyThreeSixOnEighteen B hTri
  intro S hS
  have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
  have hMapped : G.IsIndepSet (S.map f) := by
    intro x hx y hy hne hadj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hInd hi hj (fun he => hne (congrArg f he)) hadj
  have hWithin : S.map f ⊆ W := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hTW (e i).property
  have h := hSmall _ hWithin hMapped
  rw [card_map, hS.2] at h
  omega

private theorem triangle_free_independence_one_card_le_two {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 1) : W.card ≤ 2 := by
  classical
  have hClique : G.IsClique (W : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hxy
    have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
      intro u hu v hv hne' hadj
      simp only [mem_coe, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hne' rfl
      · exact hxy hadj
      · exact hxy hadj.symm
      · exact hne' rfl
    have hSub : ({x, y} : Finset (Fin 67)) ⊆ W := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have h := hSmall _ hSub hPair
    simp [hne] at h
  by_contra! hLarge
  obtain ⟨T, hTW, hSize⟩ := exists_subset_card_eq (show 3 ≤ W.card by omega)
  exact hTriangle (coe_subset.mpr hTW) ⟨hClique.subset hTW, hSize⟩

/-- The capacity outside the unique fiber depends on the occupied slots. -/
def nineAnchorRemainderCap : Nat → Nat
  | 0 => 17
  | 1 => 13
  | 2 => 8
  | 3 => 5
  | 4 => 2
  | _ => 0

open Classical in
/-- Unique vertices belonging to other anchors cannot occupy this link. -/
theorem local_anchor_link_cap_from_unique_count {I : Finset (Fin 67)} {a : Fin 67} (ha : a ∈ I) :
    let R := residue (G := G) I
    let A := tenAnchorLink (G := G) I a
    let U := ordinaryUnique (G := G) I R a
    A.card + (∑ i ∈ I, (ordinaryUnique (G := G) I R i).card) ≤ R.card + U.card := by
  let R := residue (G := G) I
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I R a
  let V := R.filter fun x => (ordinaryNeighbors (G := G) I x).card = 1
  have hEq : A ∩ V = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxV⟩ := mem_inter.mp hx
      obtain ⟨hxR, hOne⟩ := mem_filter.mp hxV
      obtain ⟨i, hi⟩ := card_eq_one.mp hOne
      have hA : a ∈ ordinaryNeighbors (G := G) I x :=
        mem_ordinaryNeighbors.mpr ⟨ha, (mem_filter.mp hxA).2.symm⟩
      have heq : a = i := by simpa only [hi, mem_singleton] using hA
      exact mem_filter.mpr ⟨hxR, heq.symm ▸ hi⟩
    · intro hx
      obtain ⟨hxR, hOrd⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨tenAnchorUniqueLink ha hx, mem_filter.mpr ⟨hxR, by simp [hOrd]⟩⟩
  have hPart := card_sdiff_add_card_inter A V
  rw [hEq] at hPart
  have hV : V ⊆ R := filter_subset _ _
  have hSubset : A \ V ⊆ R \ V := by
    intro x hx
    obtain ⟨hxA, hxV⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp hxA).1, hxV⟩
  have hLe := card_mono hSubset
  have hR := card_sdiff_add_card_eq_card hV
  have hQ : V.card = ∑ i ∈ I, (ordinaryUnique (G := G) I R i).card :=
    (ordinaryUnique_card_sum I R).symm
  change A.card + (∑ i ∈ I, (ordinaryUnique (G := G) I R i).card) ≤ R.card + U.card
  omega

open Classical in
theorem nine_anchor_conditioned_link_cap {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9) (ha : a ∈ I) :
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
    p + q ≤ 5 ∧ q ≤ 2 ∧
      (tenAnchorLink (G := G) I a).card ≤ q + nineAnchorRemainderCap (p + q) := by
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  let p := (privateGroup (G := G) I a).card
  let q := U.card
  have hBudget (J : Finset (Fin 67)) (hJSub : J ⊆ W) (hJ : G.IsIndepSet J) : J.card + (p + q) ≤ 5 := by
    have h := local_anchor_link_independent_budget hG hNo14 hI ha hJSub hJ
    change J.card + p + q + I.card ≤ 14 at h
    omega
  have hOccupied : p + q ≤ 5 := by simpa using hBudget ∅ (empty_subset _) (by simp)
  have hQ : q ≤ 2 := ten_anchor_unique_le_two hG hLocal ha
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hSW hS
    exact ten_anchor_link_triangle_free hG (hSW.trans (coe_subset.mpr sdiff_subset)) hS
  have hPart : W.card + q = A.card := by
    have h := card_sdiff_add_card_inter A U
    rw [inter_eq_right.mpr (tenAnchorUniqueLink ha)] at h
    exact h
  have hCap : W.card ≤ nineAnchorRemainderCap (p + q) := by
    interval_cases hEq : p + q <;> simp only [nineAnchorRemainderCap]
    · exact triangle_free_independence_five_card_le_seventeen hTriangle (fun J hJ hInd => by
        have h := hBudget J hJ hInd
        omega)
    · exact triangleFree_independentFour_card_le_thirteen ramseyThreeFiveOnFourteen hTriangle
        (fun J hJ hInd => by have h := hBudget J hJ hInd; omega)
    · exact triangleFree_independentThree_card_le_eight hTriangle
        (fun J hJ hInd => by have h := hBudget J hJ hInd; omega)
    · exact triangleFree_independentTwo_card_le_five hTriangle
        (fun J hJ hInd => by have h := hBudget J hJ hInd; omega)
    · exact triangle_free_independence_one_card_le_two hTriangle
        (fun J hJ hInd => by have h := hBudget J hJ hInd; omega)
    · have hEmpty : W = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hSing : G.IsIndepSet ({x} : Finset (Fin 67)) := by
          intro y hy z hz hne _
          simp only [mem_coe, mem_singleton] at hy hz
          exact hne (hy.trans hz.symm)
        have h := hBudget _ (singleton_subset_iff.mpr hx) hSing
        simp only [card_singleton] at h
        omega
      simp [hEmpty]
  change p + q ≤ 5 ∧ q ≤ 2 ∧ A.card ≤ q + nineAnchorRemainderCap (p + q)
  exact ⟨hOccupied, hQ, by omega⟩

end Erdos151.Order67
