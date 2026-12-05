import Order67RootedCutLargeIndependent
import Order67RootedCutPairPhysical

/-! Every physical cut satisfies the remaining mixed independent-five-set conditions. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private theorem rooted_cut_group_physical {n d k : Nat} {G : SimpleGraph (Fin n)} {rows : Array Nat}
    (e : Fin d ↪ Fin n) (hAdj : ∀ i j, G.Adj (e i) (e j) ↔ (atlasGraphOfRows rows).Adj i j)
    {group : List (Fin d)} (hg : group ∈ rootedCutIndependentGroups d k rows) :
    (group.toFinset.map e).card = k ∧ G.IsIndepSet (group.toFinset.map e) := by
  have h := (List.mem_filter.mp hg).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨(card_map _).trans h.1, ?_⟩
  intro x hx y hy _ hadj
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  have hCheck := List.all_eq_true.mp (List.all_eq_true.mp h.2 i (List.mem_toFinset.mp hi)) j (List.mem_toFinset.mp hj)
  have hActual := (residualRootAdj_iff rows i j).mpr ((hAdj i j).mp hadj)
  simp [hActual] at hCheck

open Classical in
theorem rooted_cut_single_independent_of_physical {n d s : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {far : Array Nat} {eN : Fin d ↪ Fin n} {eS : Fin s ↪ Fin n}
    (hGc : Gᶜ.CliqueFree 5) (hSeparate : ∀ i j, eS j ≠ eN i)
    (hFar : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j)
    (i : Fin d) : rootedCutSingleIndependentCheck s far (rootedCutPhysicalMasks G eS eN i.val) = true := by
  apply List.all_eq_true.mpr
  intro group hg
  obtain ⟨hCard, hInd⟩ := rooted_cut_group_physical eS hFar hg
  have hClique : Gᶜ.IsNClique 4 (group.toFinset.map eS) :=
    ⟨by simpa only [isClique_compl] using hInd, hCard⟩
  by_contra hNone
  apply hGc _ (hClique.insert (a := eN i) ?_)
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
  refine (G.compl_adj _ _).mpr ⟨(hSeparate i j).symm, ?_⟩
  intro hadj
  exact hNone (List.any_eq_true.mpr ⟨j, List.mem_toFinset.mp hj,
    (residual_root_labeled_cross_bit eS eN i j).mpr hadj⟩)

open Classical in
theorem rooted_cut_large_independent_of_physical {n d s : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {near far : Array Nat} {eN : Fin d ↪ Fin n} {eS : Fin s ↪ Fin n}
    (hGc : Gᶜ.CliqueFree 5) (hSeparate : ∀ i j, eS j ≠ eN i)
    (hNear : ∀ i j, G.Adj (eN i) (eN j) ↔ (atlasGraphOfRows near).Adj i j)
    (hFar : ∀ i j, G.Adj (eS i) (eS j) ↔ (atlasGraphOfRows far).Adj i j)
    (masks : Nat → Nat) (hMasks : ∀ i < d, masks i = rootedCutPhysicalMasks G eS eN i) :
    rootedCutLargeIndependentCheck d s near far masks = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply List.all_eq_true.mpr
  intro P hP
  apply List.all_eq_true.mpr
  intro Q hQ
  obtain ⟨hPCard, hPInd⟩ := rooted_cut_group_physical eN hNear hP
  obtain ⟨hQCard, hQInd⟩ := rooted_cut_group_physical eS hFar hQ
  let A := P.toFinset.map eN
  let B := Q.toFinset.map eS
  have hDis : Disjoint A B := disjoint_left.mpr fun x hA hB => by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hA
    obtain ⟨j, _, he⟩ := mem_map.mp hB
    exact hSeparate i j he
  have hSize : (A ∪ B).card = 5 := by
    rw [card_union_of_disjoint hDis, hPCard, hQCard]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  by_contra hNone
  have hMiss (x : Fin n) (hx : x ∈ A) (y : Fin n) (hy : y ∈ B) : ¬ G.Adj x y := by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    intro hadj
    have hBit : (masks i.val).testBit j.val = true := by
      rw [hMasks i.val i.isLt]
      exact (residual_root_labeled_cross_bit eS eN i j).mpr hadj
    exact hNone (List.any_eq_true.mpr ⟨i, List.mem_toFinset.mp hi,
      List.any_eq_true.mpr ⟨j, List.mem_toFinset.mp hj, hBit⟩⟩)
  have hInd : G.IsIndepSet (A ∪ B : Finset (Fin n)) := by
    intro x hx y hy hne hadj
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hPInd hx hy hne hadj
    · exact hMiss x hx y hy hadj
    · exact hMiss y hy x hx hadj.symm
    · exact hQInd hx hy hne hadj
  exact hGc _ ⟨by simpa only [isClique_compl] using hInd, hSize⟩

end Erdos151.Order67
