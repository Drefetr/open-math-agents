import Order67TenAnchorCross

/-! Baseline and single-unique cross costs for size-two ten-anchor groups. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

/-- A set of independence at most two in a four-clique-free graph has size at most eight. -/
theorem card_le_eight_of_independent_two {n : Nat} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} (hG : G.CliqueFree 4)
    (hT : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 2) : T.card ≤ 8 := by
  classical
  by_contra! hBig
  obtain ⟨W, hW, hNine⟩ := exists_subset_card_eq (show 9 ≤ T.card by omega)
  let e : Fin 9 ≃ W := (Fintype.equivFinOfCardEq (by simpa using hNine)).symm
  let f : Fin 9 ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap f
  have hCl : B.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap f G).isContained
  have hTri : Bᶜ.CliqueFree 3 := by
    intro S hs
    have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hs.1
    have hLift : G.IsIndepSet (S.map f) := by
      intro x hx y hy hne hadj
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hInd hi hj (fun h => hne (congrArg f h)) hadj
    have hSub : S.map f ⊆ T := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hW (e i).property
    have hc := hT _ hSub hLift
    rw [card_map, hs.2] at hc
    omega
  exact ramseyThreeFourOnNine Bᶜ hTri (by simpa only [compl_compl] using hCl)

/-- A set of independence at most one in a four-clique-free graph has size at most three. -/
theorem card_le_three_of_independent_one {n : Nat} {G : SimpleGraph (Fin n)}
    {T : Finset (Fin n)} (hG : G.CliqueFree 4)
    (hT : ∀ S ⊆ T, G.IsIndepSet S → S.card ≤ 1) : T.card ≤ 3 := by
  classical
  have hClique : G.IsClique (T : Set (Fin n)) := by
    intro x hx y hy hne
    by_contra hMissing
    let S : Finset (Fin n) := {x, y}
    have hInd : G.IsIndepSet S := by
      intro u hu v hv hUV hadj
      simp only [mem_coe, S, mem_insert, mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hUV rfl
      · exact hMissing hadj
      · exact hMissing hadj.symm
      · exact hUV rfl
    have hCard : S.card = 2 := by simp [S, hne]
    have hCap := hT S (insert_subset hx (singleton_subset_iff.mpr hy)) hInd
    omega
  by_contra! hBig
  obtain ⟨S, hS, hFour⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
  exact hG S ⟨hClique.subset hS, hFour⟩

theorem ten_anchor_size_two_untouched_independent_bound {I : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hTwo : (privateGroup (G := G) I a).card = 2) :
    ∀ S ⊆ tenAnchorUntouched G I (privateGroup (G := G) I a), G.IsIndepSet S → S.card ≤ 2 := by
  intro S hS hInd
  have h := ten_anchor_untouched_independent_budget hNo14 hI hSize ha Subset.rfl hS hInd
  rw [hTwo] at h
  omega

theorem ten_anchor_size_two_baseline_cross_cost {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2) :
    let R := residue (G := G) I
    R.card - 8 ≤ crossContacts (G := G) I R a := by
  let R := residue (G := G) I
  let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
  have hT : T.card ≤ 8 := card_le_eight_of_independent_two hG
    (ten_anchor_size_two_untouched_independent_bound hNo14 hI hSize ha hTwo)
  have hc := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hc
  change R.card - 8 ≤ crossContacts (G := G) I R a
  omega

theorem ten_anchor_size_two_unique_cross_cost {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (ha : a ∈ I) (hTwo : (privateGroup (G := G) I a).card = 2)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let R := residue (G := G) I
    R.card - 6 ≤ crossContacts (G := G) I R a := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hT, hB, hW⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hT
  change P.card + B.card ≤ 4 at hB
  have hPC : P.card = 2 := hTwo
  have hWC : W.card ≤ 3 := card_le_three_of_independent_one hG (fun S hs hInd => by
    have hc := hW S hs hInd
    change P.card + S.card ≤ 3 at hc
    omega)
  have hc := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hc
  change R.card - 6 ≤ crossContacts (G := G) I R a
  omega

end Erdos151.Order67
