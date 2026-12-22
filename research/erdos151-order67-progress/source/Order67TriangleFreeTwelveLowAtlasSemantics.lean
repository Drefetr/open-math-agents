import Order67TriangleFreeTwelveLowAtlasCheck
import Order67RootedCutPackedTables
import Order67ResidualRootGraph
import Order67ResidualRootColumnDegrees

/-! A reconstructed triangle-free cut satisfies the finite atlas checks. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private def threeNear : Fin 3 ↪ ResidualRootLabel 8 3 :=
  ⟨fun i => some (.inl i), fun _ _ h => Sum.inl.inj (Option.some.inj h)⟩

private def eightFar : Fin 8 ↪ ResidualRootLabel 8 3 :=
  ⟨fun i => some (.inr i), fun _ _ h => Sum.inr.inj (Option.some.inj h)⟩

private theorem triangle_free_twelve_cross_touches {far outside : Array Nat} {masks : Nat → Nat}
    (hExterior : ∀ a b : Fin 8, (atlasGraphOfRows outside)ᶜ.Adj a b ↔ (atlasGraphOfRows far).Adj a b)
    (hFree : (residualRootGraph 8 3 outside #[0,0,0] masks)ᶜ.CliqueFree 5)
    {P : Finset (Fin 3)} {Q : Finset (Fin 8)} (hSize : P.card + Q.card = 5)
    (hQ : (atlasGraphOfRows (n := 8) far).IsIndepSet Q) :
    ∃ p ∈ P, ∃ q ∈ Q, (masks p.val).testBit q.val = true := by
  let H := residualRootGraph 8 3 outside #[0,0,0] masks
  let A := P.map threeNear
  let B := Q.map eightFar
  have hSep : Disjoint A B := disjoint_left.mpr fun x hA hB => by
    obtain ⟨p, _, rfl⟩ := mem_map.mp hA
    obtain ⟨q, _, he⟩ := mem_map.mp hB
    change (some (.inr q) : ResidualRootLabel 8 3) = some (.inl p) at he
    have hEq : (Sum.inr q : Fin 3 ⊕ Fin 8) = Sum.inl p := Option.some.inj he
    cases hEq
  have hCard : (A ∪ B).card = 5 := by
    rw [card_union_of_disjoint hSep]
    simpa only [A, B, card_map] using hSize
  have hNear : ∀ p q : Fin 3, ¬ H.Adj (threeNear p) (threeNear q) := by
    change ∀ p q : Fin 3, ¬ (atlasGraphOfRows #[0,0,0]).Adj p q
    decide +kernel
  by_contra! hMiss
  have hInd : H.IsIndepSet (A ∪ B : Finset (ResidualRootLabel 8 3)) := by
    intro x hx y hy hne hadj
    rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
    · obtain ⟨p, _, rfl⟩ := mem_map.mp hxA
      obtain ⟨q, _, rfl⟩ := mem_map.mp hyA
      exact hNear p q hadj
    · obtain ⟨p, hp, rfl⟩ := mem_map.mp hxA
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hyB
      exact hMiss p hp q hq hadj
    · obtain ⟨p, hp, rfl⟩ := mem_map.mp hxB
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hyA
      exact hMiss q hq p hp hadj
    · obtain ⟨p, hp, rfl⟩ := mem_map.mp hxB
      obtain ⟨q, hq, rfl⟩ := mem_map.mp hyB
      exact hQ hp hq (fun he => hne (congrArg eightFar he)) ((hExterior p q).mp hadj)
  exact hFree _ ⟨by simpa only [isClique_compl] using hInd, hCard⟩

private theorem triangle_free_twelve_row_of_model {far outside : Array Nat} {masks : Nat → Nat}
    (hExterior : ∀ a b : Fin 8, (atlasGraphOfRows outside)ᶜ.Adj a b ↔ (atlasGraphOfRows far).Adj a b)
    (hFree : (residualRootGraph 8 3 outside #[0,0,0] masks).CliqueFree 3)
    (i : Fin 3) (hBound : masks i.val < 2 ^ 8)
    (hWidth : 2 ≤ residualRootMaskCard 8 (masks i.val) ∧ residualRootMaskCard 8 (masks i.val) ≤ 3) :
    masks i.val ∈ triangleFreeTwelveRootRowOptions far := by
  apply List.mem_filter.mpr
  constructor
  · have h := rooted_cut_mask_options_mem hBound (show residualRootMaskCard 8 (masks i.val) ≤ 8 by omega) rfl
    rcases (show residualRootMaskCard 8 (masks i.val) = 2 ∨ residualRootMaskCard 8 (masks i.val) = 3 by omega)
      with hTwo | hThree
    · rw [hTwo] at h
      exact List.mem_append.mpr (Or.inl (by simpa [rootedCutMaskOptions] using h))
    · rw [hThree] at h
      exact List.mem_append.mpr (Or.inr (by simpa [rootedCutMaskOptions] using h))
  · rw [rooted_cut_packed_common_at far hBound]
    apply List.all_eq_true.mpr
    rintro ⟨a, b⟩ hab
    obtain ⟨hPair, hAdj⟩ := List.mem_filter.mp hab
    obtain ⟨ha, hb, _⟩ := (residual_root_pairs_membership 8 a b).mp hPair
    let x : Fin 8 := ⟨a, ha⟩
    let y : Fin 8 := ⟨b, hb⟩
    let H := residualRootGraph 8 3 outside #[0,0,0] masks
    have hxy : H.Adj (eightFar x) (eightFar y) := (hExterior x y).mpr ((residualRootAdj_iff far x y).mp hAdj)
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hBoth
    simp only [Bool.and_eq_true] at hBoth
    obtain ⟨hx, hy⟩ := hBoth
    have hXi : H.Adj (threeNear i) (eightFar x) := hx
    have hYi : H.Adj (threeNear i) (eightFar y) := hy
    have hTriangle : H.IsNClique 3 {threeNear i, eightFar x, eightFar y} :=
      is3Clique_iff.mpr ⟨threeNear i, eightFar x, eightFar y, hXi, hYi, hxy, rfl⟩
    exact hFree _ hTriangle

private theorem triangle_free_twelve_pair_of_model {far outside : Array Nat} {masks : Nat → Nat}
    (hExterior : ∀ a b : Fin 8, (atlasGraphOfRows outside)ᶜ.Adj a b ↔ (atlasGraphOfRows far).Adj a b)
    (hFree : (residualRootGraph 8 3 outside #[0,0,0] masks)ᶜ.CliqueFree 5)
    (hBounds : ∀ i : Fin 3, masks i.val < 2 ^ 8) (i j : Fin 3) (hij : i < j) :
    (rootedCutPackedTables 8 far).touching.testBit (masks i.val ||| masks j.val) = true := by
  rw [rooted_cut_packed_touching_at far (Nat.or_lt_two_pow (hBounds i) (hBounds j))]
  apply List.all_eq_true.mpr
  rintro ⟨a, b, c⟩ habc
  obtain ⟨hTriple, hNo⟩ := List.mem_filter.mp habc
  obtain ⟨ha, hb, hc, hab, hbc⟩ := (residual_root_triples_membership 8 a b c).mp hTriple
  let x : Fin 8 := ⟨a, ha⟩
  let y : Fin 8 := ⟨b, hb⟩
  let z : Fin 8 := ⟨c, hc⟩
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNo
  let F : SimpleGraph (Fin 8) := atlasGraphOfRows far
  have hFar (u v : Fin 8) (hLt : u < v) (hAdj : residualRootAdj far u.val v.val = false) : Fᶜ.Adj u v :=
    F.compl_adj u v |>.mpr ⟨hLt.ne, fun h => by simpa [hAdj] using (residualRootAdj_iff far u v).mpr h⟩
  have hQ : Fᶜ.IsNClique 3 {x, y, z} := by
    exact is3Clique_iff.mpr ⟨x, y, z, hFar x y hab hNo.1.1, hFar x z (hab.trans hbc) hNo.1.2,
      hFar y z hbc hNo.2, rfl⟩
  obtain ⟨p, hp, q, hq, hbit⟩ := triangle_free_twelve_cross_touches hExterior hFree
    (P := {i, j}) (Q := {x, y, z}) (by rw [hQ.2]; simp [hij.ne])
    (by simpa only [isClique_compl] using hQ.1)
  simp only [mem_insert, mem_singleton] at hp hq
  simp only [Nat.testBit_or]
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    dsimp [x, y, z] at hbit <;> simp [hbit]

theorem triangle_free_twelve_root_checks_of_model {far outside : Array Nat} {masks : Nat → Nat} {budget : Nat}
    (hExterior : ∀ a b : Fin 8, (atlasGraphOfRows outside)ᶜ.Adj a b ↔ (atlasGraphOfRows far).Adj a b)
    (hFree : (residualRootGraph 8 3 outside #[0,0,0] masks).CliqueFree 3)
    (hFreeC : (residualRootGraph 8 3 outside #[0,0,0] masks)ᶜ.CliqueFree 5)
    (hBounds : ∀ i : Fin 3, masks i.val < 2 ^ 8)
    (hWidth : ∀ i : Fin 3, 2 ≤ residualRootMaskCard 8 (masks i.val) ∧ residualRootMaskCard 8 (masks i.val) ≤ 3)
    (hTotal : ((List.range 3).map fun i => residualRootMaskCard 8 (masks i)).sum ≤ budget)
    (hCol : ∀ j : Fin 8, 3 ≤ residualRootColumnDegree 8 3 outside masks j.val ∧
      residualRootColumnDegree 8 3 outside masks j.val ≤ 4) :
    (∀ i : Fin 3, masks i.val ∈ triangleFreeTwelveRootRowOptions far) ∧
    (∀ i j : Fin 3, i < j →
      (rootedCutPackedTables 8 far).touching.testBit (masks i.val ||| masks j.val) = true) ∧
    triangleFreeTwelveRootLeaf far outside budget (fun i => masks i.val) = true := by
  refine ⟨fun i => triangle_free_twelve_row_of_model hExterior hFree i (hBounds i) (hWidth i),
    triangle_free_twelve_pair_of_model hExterior hFreeC hBounds, ?_⟩
  simp only [triangleFreeTwelveRootLeaf, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hTotal, ?_⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro j hj
    have hCount : ((List.finRange 3).filter fun i => (masks i.val).testBit j).length =
        ((List.range 3).filter fun i => (masks i).testBit j).length := by
      have hMap : (List.finRange 3).map Fin.val = List.range 3 := by decide +kernel
      rw [← hMap, List.filter_map, List.length_map]
      rfl
    apply decide_eq_true
    simpa only [residualRootColumnDegree, Fin.val_mk, hCount] using hCol ⟨j, List.mem_range.mp hj⟩
  · apply List.all_eq_true.mpr
    intro group hg
    have h := (List.mem_filter.mp hg).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hQ : (atlasGraphOfRows (n := 8) far).IsIndepSet group.toFinset := by
      intro a ha b hb _ hAdj
      have ha' := List.mem_toFinset.mp (show a ∈ group.toFinset from ha)
      have hb' := List.mem_toFinset.mp (show b ∈ group.toFinset from hb)
      have hCheck := List.all_eq_true.mp (List.all_eq_true.mp h.2 a ha') b hb'
      have hActual := (residualRootAdj_iff far a b).mpr hAdj
      simp [hActual] at hCheck
    obtain ⟨p, _, q, hq, hBit⟩ := triangle_free_twelve_cross_touches hExterior hFreeC
      (P := univ) (Q := group.toFinset) (by simp [h.1]) hQ
    apply List.any_eq_true.mpr
    refine ⟨q, List.mem_toFinset.mp hq, ?_⟩
    fin_cases p <;> simp [hBit]

end Erdos151.Order67
