import Order67PrivateGroups

/-! Ordinary missed sets transfer both size budgets to the induced graph. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

private theorem independent_anticomplete_union {n : Nat} {G : SimpleGraph (Fin n)}
    {S T : Finset (Fin n)} (hS : G.IsIndepSet S) (hT : G.IsIndepSet T)
    (hX : ∀ v ∈ S, ∀ z ∈ T, ¬ G.Adj v z) : G.IsIndepSet (↑(S ∪ T) : Set (Fin n)) := by
  intro x hx y hy hne he
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hS hx hy hne he
  · exact hX x hx y hy he
  · exact hX y hy x hx he.symm
  · exact hT hx hy hne he

theorem ordinary_missed_set_of_residual_exclusion {n a s b : Nat} {G : SimpleGraph (Fin n)}
    {S D : Finset (Fin n)} (hG : G.CliqueFree 4) (ha : G.indepNum ≤ a)
    (hs : ∀ T, Safe G T → T.card ≤ s) (hS : G.IsIndepSet S) (hd : Disjoint S D)
    (hx : ∀ v ∈ S, ∀ z ∈ D, ¬ G.Adj v z)
    (exclude : ∀ F : SimpleGraph (Fin (b+1)), F.CliqueFree 4 → F.indepNum ≤ a-S.card →
      (∀ T, Safe F T → T.card ≤ s-S.card) → False) : D.card ≤ b := by
  classical
  by_contra! hlarge
  obtain ⟨R,hRD,hcard⟩ := exists_subset_card_eq (show b+1 ≤ D.card by omega)
  let e := (R.orderEmbOfFin hcard).toEmbedding
  let F := G.comap e
  have hsub (T : Finset (Fin (b+1))) : T.map e ⊆ D := by
    intro v hv
    obtain ⟨z,_,rfl⟩ := mem_map.mp hv
    exact hRD (R.orderEmbOfFin_mem hcard z)
  apply exclude F (hG.comap (SimpleGraph.Embedding.comap e G).isContained)
  · obtain ⟨I,hi⟩ := F.exists_isNIndepSet_indepNum
    have hI : G.IsIndepSet (I.map e) := by
      intro x hx y hy hne hadj
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact hi.1 hu hv (fun he => hne (congrArg e he)) hadj
    have h := (independent_anticomplete_union hS hI (fun v hv z hz => hx v hv z (hsub I hz))).card_le_indepNum.trans ha
    rw [card_union_of_disjoint (hd.mono_right (hsub I)),card_map,hi.2] at h
    omega
  · intro T hT
    have h := hs _ (safe_union_of_anticomplete (safe_of_isIndepSet hS) (safe_map_comap e hT)
      (fun v hv z hz => hx v hv z (hsub T hz)))
    rw [card_union_of_disjoint (hd.mono_right (hsub T)),card_map] at h
    omega

/-- At a deficit of two in independence, the nine-vertex Ramsey theorem already closes the residual. -/
theorem ordinary_missed_set_le_eight_of_rank_gap_two {n : Nat} {G : SimpleGraph (Fin n)}
    {S D : Finset (Fin n)} (hG : G.CliqueFree 4) (hS : G.IsIndepSet S)
    (ha : G.indepNum ≤ S.card+2) (hd : Disjoint S D)
    (hx : ∀ v ∈ S, ∀ z ∈ D, ¬ G.Adj v z) : D.card ≤ 8 := by
  classical
  apply card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine (by simpa using hG)
  intro T hTD hTri
  have hI : G.IsIndepSet T := by simpa only [isClique_compl] using hTri.1
  have hTD' : T ⊆ D := coe_subset.mp hTD
  have h := (independent_anticomplete_union hS hI (fun v hv z hz => hx v hv z (hTD' hz))).card_le_indepNum.trans ha
  rw [card_union_of_disjoint (hd.mono_right hTD'),hTri.2] at h
  omega

theorem low_ordinary_coverage_of_missed_bound {n b : Nat} {G : SimpleGraph (Fin n)}
    {H S : Finset (Fin n)} (hSH : S ⊆ H) :
    let D := (univ \ S).filter fun z => ∀ v ∈ S, ¬ G.Adj v z
    let hits := (univ \ H).filter fun z => ∃ v ∈ S, G.Adj v z
    D.card ≤ b → (univ \ H).card + (D ∩ H).card ≤ hits.card + b := by
  classical
  intro D hits hD
  have hSplit : (univ \ H) \ hits = D \ H := by
    ext z
    by_cases hz : z ∈ H
    · simp [D,hits,hz]
    · have hzS : z ∉ S := fun h => hz (hSH h)
      simp [D,hits,hz,hzS]
  have hle := card_le_card (show hits ⊆ univ \ H from filter_subset _ _)
  have hL := congrArg Finset.card hSplit
  rw [card_sdiff_of_subset (show hits ⊆ univ \ H from filter_subset _ _)] at hL
  have hpart := card_sdiff_add_card_inter D H
  omega

#print axioms ordinary_missed_set_of_residual_exclusion
#print axioms ordinary_missed_set_le_eight_of_rank_gap_two
#print axioms low_ordinary_coverage_of_missed_bound
end Erdos151.Order67
