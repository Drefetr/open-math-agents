import Order67TenAnchorLinkCaps

/-! Discharge the ten-anchor Ramsey input from R(3,4) ≤ 9. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem triangleFree_independentThree_le_eight14 {J : SimpleGraph (Fin 14)}
    {W : Finset (Fin 14)} (hTriangle : J.CliqueFreeOn (W : Set (Fin 14)) 3)
    (hSmall : ∀ T ⊆ W, J.IsIndepSet T → T.card ≤ 3) : W.card ≤ 8 := by
  classical
  by_contra! hLarge
  obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 9 ≤ W.card by omega)
  let e : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hSize)
  let f : Fin 9 ↪ Fin 14 := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle9 : (J.comap f).CliqueFree 3 := by
    intro T hT
    have hTJ := hT.map.mono (map_comap_le f J)
    apply hTriangle ?_ hTJ
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hSW (e.symm i).property
  have hNoFour : (J.comap f)ᶜ.CliqueFree 4 := by
    intro T hT
    have hIndT : (J.comap f).IsIndepSet T := by simpa only [isClique_compl] using hT.1
    have hIndMap : J.IsIndepSet (T.map f) := by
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
  exact ramseyThreeFourOnNine (J.comap f) hTriangle9 hNoFour

/-- R(3,5) ≤ 14 follows from R(3,4) ≤ 9. -/
theorem ramseyThreeFiveOnFourteen : RamseyThreeFiveOnFourteen := by
  intro J hTriangle hNoFive
  classical
  have hMaxDegree (v : Fin 14) : J.degree v ≤ 4 := by
    rw [← J.card_neighborFinset_eq_degree]
    by_contra! hBig
    obtain ⟨T, hTN, hTCard⟩ := exists_subset_card_eq (show 5 ≤ (J.neighborFinset v).card by omega)
    have hIndependent : J.IsIndepSet T := by
      intro x hx y hy hne
      exact (J.isIndepSet_neighborSet_of_triangleFree hTriangle v)
        ((J.mem_neighborFinset _ _).mp (hTN hx))
        ((J.mem_neighborFinset _ _).mp (hTN hy)) hne
    have hClique : Jᶜ.IsNClique 5 T := ⟨by simpa only [isClique_compl] using hIndependent, hTCard⟩
    exact hNoFive T hClique
  let v : Fin 14 := 0
  let W := Jᶜ.neighborFinset v
  have hNine : 9 ≤ W.card := by
    change 9 ≤ (Jᶜ.neighborFinset v).card
    rw [Jᶜ.card_neighborFinset_eq_degree, J.degree_compl, Fintype.card_fin]
    have h := hMaxDegree v
    omega
  have hWithin : J.CliqueFreeOn (W : Set (Fin 14)) 3 := by
    intro T _ hT
    exact hTriangle T hT
  have hSmall : ∀ T ⊆ W, J.IsIndepSet T → T.card ≤ 3 := by
    intro T hTW hIndependent
    by_contra! hBig
    obtain ⟨U, hUT, hUCard⟩ := exists_subset_card_eq (show 4 ≤ T.card by omega)
    have hIndU : J.IsIndepSet U := hIndependent.mono (coe_subset.mpr hUT)
    have hCliqueU : Jᶜ.IsNClique 4 U := ⟨by simpa only [isClique_compl] using hIndU, hUCard⟩
    apply hNoFive _
    apply hCliqueU.insert (a := v)
    intro x hx
    exact (Jᶜ.mem_neighborFinset v x).mp (hTW (hUT hx))
  have hEight := triangleFree_independentThree_le_eight14 hWithin hSmall
  omega

/-- The conditioned ten-anchor table holds without additional Ramsey assumptions. -/
theorem ten_anchor_conditioned_link_cap_unconditional {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a : Fin 67} (hClique : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hI : G.IsIndepSet I)
    (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) (ha : a ∈ I) :
    (tenAnchorLink (G := G) I a).card ≤ tenAnchorConditionedLinkCap
      (TwelveAnchorFloor.privateGroup (G := G) I a).card
      (TwelveAnchorFloor.ordinaryUnique (G := G) I (TwelveAnchorFloor.residue (G := G) I) a).card :=
  ten_anchor_conditioned_link_cap ramseyThreeFiveOnFourteen hClique hNo14 hI hLocal hSize ha

end Erdos151.Order67
