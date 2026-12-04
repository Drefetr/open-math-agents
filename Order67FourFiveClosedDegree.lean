import Order67TenAnchorSizeTwoCost

/-! A degree class closed under adjacency in a (4,5) graph of order above sixteen. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem anticomplete_part_card_le_eight {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {A B : Finset (Fin n)}
    (hB : 4 ≤ B.card) (hDis : Disjoint A B) (hAnti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) : A.card ≤ 8 := by
  have hPair : ∃ J ⊆ B, G.IsIndepSet J ∧ 2 ≤ J.card := by
    by_contra! hNone
    have hThree := card_le_three_of_independent_one hG (fun J hJ hInd => by
      have h := hNone J hJ hInd
      omega)
    omega
  obtain ⟨J, hJ, hJInd, hJCard⟩ := hPair
  apply card_le_eight_of_independent_two hG
  intro K hK hKInd
  have hUnion : G.IsIndepSet (K ∪ J : Finset (Fin n)) := by
    intro x hx y hy hne hAdj
    rcases mem_union.mp hx with hxK | hxJ <;> rcases mem_union.mp hy with hyK | hyJ
    · exact hKInd hxK hyK hne hAdj
    · exact hAnti x (hK hxK) y (hJ hyJ) hAdj
    · exact hAnti y (hK hyK) x (hJ hxJ) hAdj.symm
    · exact hJInd hxJ hyJ hne hAdj
  have hSize : (K ∪ J).card ≤ 4 := by
    by_contra! hLarge
    obtain ⟨L, hL, hCard⟩ := exists_subset_card_eq (show 5 ≤ (K ∪ J).card by omega)
    exact hGc L ⟨by simpa only [isClique_compl] using hUnion.mono (coe_subset.mpr hL), hCard⟩
  rw [card_union_of_disjoint (hDis.mono hK hJ)] at hSize
  omega

open Classical in
theorem four_five_closed_min_degree_is_regular {n d : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hn : 16 < n) (hd : 4 ≤ d) (hMin : ∀ x, d ≤ G.degree x)
    {v : Fin n} (hv : G.degree v = d)
    (hClosed : ∀ a, G.degree a = d → ∀ b, G.Adj a b → G.degree b = d) (w : Fin n) : G.degree w = d := by
  let A := (univ : Finset (Fin n)).filter (fun x => G.degree x = d)
  let B := (univ : Finset (Fin n)).filter (fun x => G.degree x ≠ d)
  by_contra hw
  have hAnti (a : Fin n) (ha : a ∈ A) (b : Fin n) (hb : b ∈ B) : ¬G.Adj a b := fun hab =>
    (mem_filter.mp hb).2 (hClosed a (mem_filter.mp ha).2 b hab)
  have hACard : 4 ≤ A.card := by
    have hSub : G.neighborFinset v ⊆ A := fun y hy => mem_filter.mpr
      ⟨mem_univ _, hClosed v hv y ((G.mem_neighborFinset _ _).mp hy)⟩
    have h := card_le_card hSub
    rw [G.card_neighborFinset_eq_degree, hv] at h
    exact hd.trans h
  have hBCard : 4 ≤ B.card := by
    have hwB : w ∈ B := mem_filter.mpr ⟨mem_univ _, hw⟩
    have hSub : G.neighborFinset w ⊆ B := by
      intro y hy
      refine mem_filter.mpr ⟨mem_univ _, fun hDegree => ?_⟩
      exact hAnti y (mem_filter.mpr ⟨mem_univ _, hDegree⟩) w hwB
        ((G.mem_neighborFinset _ _).mp hy).symm
    have h := card_le_card hSub
    rw [G.card_neighborFinset_eq_degree] at h
    exact hd.trans ((hMin w).trans h)
  have hDis : Disjoint A B := disjoint_left.mpr fun y ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have hA := anticomplete_part_card_le_eight hG hGc hBCard hDis hAnti
  have hB := anticomplete_part_card_le_eight hG hGc hACard hDis.symm
    (fun b hb a ha hab => hAnti a ha b hb hab.symm)
  have hSplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun y => G.degree y = d)
  rw [card_univ, Fintype.card_fin] at hSplit
  change A.card + B.card = n at hSplit
  omega

end Erdos151.Order67
