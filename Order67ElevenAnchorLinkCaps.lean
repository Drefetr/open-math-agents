import Order67ElevenAnchorLinkBudget

/-! Ramsey bounds for eleven-anchor links. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}

private theorem elevenLink_triangleFree_independentThree_card_le_eight {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 3) : W.card ≤ 8 := by
  classical
  by_contra! hLarge
  obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 9 ≤ W.card by omega)
  let e : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hSize)
  let f : Fin 9 ↪ Fin 67 := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle9 : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hTriangle ?_ hTG
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hSW (e.symm i).property
  have hNoFour : (G.comap f)ᶜ.CliqueFree 4 := by
    intro T hT
    have hIndT : (G.comap f).IsIndepSet T := by
      simpa only [isClique_compl] using hT.1
    have hIndMap : G.IsIndepSet (T.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hIndT hi hj (fun he => hne (congrArg f he)) hxy
    have hMapSub : T.map f ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hSW (e.symm i).property
    have hb := hSmall (T.map f) hMapSub hIndMap
    rw [card_map, hT.2] at hb
    omega
  exact ramseyThreeFourOnNine (G.comap f) hTriangle9 hNoFour

private theorem elevenLink_triangleFree_independentTwo_card_le_five {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 2) : W.card ≤ 5 := by
  classical
  by_contra! hLarge
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < W.card by omega)
  let N := W.filter (G.Adj v)
  let M := W.erase v \ N
  have hNSub : N ⊆ W.erase v := by
    intro x hx
    obtain ⟨hxW, hvx⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hvx.ne.symm, hxW⟩
  have hNInd : G.IsIndepSet N := by
    intro x hx y hy hne hxy
    have hvx := (mem_filter.mp hx).2
    have hvy := (mem_filter.mp hy).2
    have ht : G.IsNClique 3 ({v, x, y} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨v, x, y, hvx, hvy, hxy, rfl⟩
    apply hTriangle ?_ ht
    intro z hz
    simp only [mem_coe, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv
    · exact (mem_filter.mp hx).1
    · exact (mem_filter.mp hy).1
  have hN : N.card ≤ 2 := hSmall N (filter_subset _ _) hNInd
  have hMClique : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxyNe
    by_contra hxy
    have hxW := mem_of_mem_erase (mem_sdiff.mp hx).1
    have hyW := mem_of_mem_erase (mem_sdiff.mp hy).1
    have hvx : ¬ G.Adj v x := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxW, h⟩)
    have hvy : ¬ G.Adj v y := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyW, h⟩)
    have hvxNe : v ≠ x := (mem_erase.mp (mem_sdiff.mp hx).1).1.symm
    have hvyNe : v ≠ y := (mem_erase.mp (mem_sdiff.mp hy).1).1.symm
    have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
      intro a ha b hb _ hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl hab
      · exact hxy hab
      · exact hxy hab.symm
      · exact G.irrefl hab
    have hTriple : G.IsIndepSet ({v, x, y} : Finset (Fin 67)) := by
      apply indep_insert_of_misses hPair
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvx
      · exact hvy
    have hSub : ({v, x, y} : Finset (Fin 67)) ⊆ W := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv
      · exact hxW
      · exact hyW
    have hb := hSmall _ hSub hTriple
    have hCard : ({v, x, y} : Finset (Fin 67)).card = 3 := by simp [hvxNe, hvyNe, hxyNe]
    omega
  have hM : M.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T, hTM, hTCard⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hCliqueT : G.IsNClique 3 T := ⟨hMClique.subset (coe_subset.mpr hTM), hTCard⟩
    apply hTriangle ?_ hCliqueT
    exact (coe_subset.mpr hTM).trans (coe_subset.mpr ((sdiff_subset : M ⊆ W.erase v).trans (erase_subset _ _)))
  have hPart := card_sdiff_add_card_inter (W.erase v) N
  rw [inter_eq_right.mpr hNSub, card_erase_of_mem hv] at hPart
  change M.card + N.card = W.card - 1 at hPart
  omega

/-- Every ordinary link has the relevant Ramsey bound for its private size. -/
theorem eleven_anchor_link_caps {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I) :
    let p := (privateGroup (G := G) I a).card
    let A := tenAnchorLink (G := G) I a
    (p = 0 → A.card ≤ 8) ∧ (p = 1 → A.card ≤ 5) ∧
      (p = 2 → A.card ≤ 2) ∧ (p = 3 → A.card = 0) := by
  classical
  let P := privateGroup (G := G) I a
  let A := tenAnchorLink (G := G) I a
  have hTriangle : G.CliqueFreeOn (A : Set (Fin 67)) 3 := ten_anchor_link_triangle_free hG
  have hSmall (J : Finset (Fin 67)) (hJA : J ⊆ A) (hInd : G.IsIndepSet J) :
      J.card + P.card ≤ 3 := by
    exact eleven_anchor_link_independent_budget hG hNo14 hI hSize ha hInd hJA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    change P.card = 0 at hp
    apply elevenLink_triangleFree_independentThree_card_le_eight hTriangle
    intro J hJ hInd
    have h := hSmall J hJ hInd
    omega
  · intro hp
    change P.card = 1 at hp
    apply elevenLink_triangleFree_independentTwo_card_le_five hTriangle
    intro J hJ hInd
    have h := hSmall J hJ hInd
    omega
  · intro hp
    change P.card = 2 at hp
    have hClique : G.IsClique (A : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hxy
      have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
        intro b hb c hc _ hbc
        simp only [mem_coe, mem_insert, mem_singleton] at hb hc
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
        · exact G.irrefl hbc
        · exact hxy hbc
        · exact hxy hbc.symm
        · exact G.irrefl hbc
      have hSub : ({x, y} : Finset (Fin 67)) ⊆ A := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h := hSmall _ hSub hPair
      have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
      omega
    by_contra! hBig
    change 2 < A.card at hBig
    obtain ⟨T, hTA, hTCard⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
    exact hTriangle (coe_subset.mpr hTA) ⟨hClique.subset (coe_subset.mpr hTA), hTCard⟩
  · intro hp
    change P.card = 3 at hp
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hSingleton : G.IsIndepSet ({x} : Finset (Fin 67)) := by
      intro y hy z hz hne _
      simp only [mem_coe, mem_singleton] at hy hz
      exact hne (hy.trans hz.symm)
    have hSub : ({x} : Finset (Fin 67)) ⊆ A := singleton_subset_iff.mpr hx
    have h := hSmall _ hSub hSingleton
    simp only [card_singleton] at h
    omega

/-- A size-two private group forces its ordinary residual link to be a clique. -/
theorem eleven_anchor_size_two_link_clique {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hp : (privateGroup (G := G) I a).card = 2) :
    G.IsClique (tenAnchorLink (G := G) I a : Set (Fin 67)) := by
  classical
  intro x hx y hy hne
  by_contra hxy
  have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
    intro b hb c hc _ hbc
    simp only [mem_coe, mem_insert, mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact G.irrefl hbc
    · exact hxy hbc
    · exact hxy hbc.symm
    · exact G.irrefl hbc
  have hSub : ({x, y} : Finset (Fin 67)) ⊆ tenAnchorLink (G := G) I a := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have h := eleven_anchor_link_independent_budget hG hNo14 hI hSize ha hPair hSub
  have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
  rw [hp, hCard] at h
  omega

end Erdos151.Order67
