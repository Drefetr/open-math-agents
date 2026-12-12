import Order67ThirteenHighTwelveSupportProjection

/-! A necessary shortage inequality on the selected labels of an actual maximum twelve. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

def MaxWindowOn (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → ℕ)
    (S : Finset (Fin 13)) : Prop :=
  AtlasIndependentMask F S ∧ S.card ≤ 12 ∧
  (∑ i ∈ S, (7 - (cap i - contacts F univ i))) +
    (∑ i ∈ univ \ S, (2 - contacts F S i)) ≤ 2

theorem maximum_window_of_original {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67} {cap : Fin 13 → ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ y ∈ H, spokes G H y ≤ 7) (hI : G.IsIndepSet I) (hn : I.card = 12)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCap : ∀ i, bareDegree G (e i) ≤ cap i) :
    MaxWindowOn F cap (selectedLabels e I) := by
  let z : LocalEndpoint.Endpoint G H I :=
    ⟨I,0,hI,ordinary_local_of_maximum_independent hI (hn.trans hAlpha.symm),.refl I⟩
  have hAll := z.all_high_shortages ctx hH
  have hF : z.floor = 84 := by simp [LocalEndpoint.Endpoint.floor,z,hn]
  have hMark : z.markCount = 0 := by
    have hEmpty : z.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => by
      obtain ⟨hyH,hy8⟩ := mem_filter.mp hy
      have := hSp y hyH
      omega)
    simp [LocalEndpoint.Endpoint.markCount,hEmpty]
  rw [hF,hMark] at hAll
  obtain ⟨hInd,hSize⟩ := RankTenJoint.labeled_selected_shape hImage hAdj hI
  refine ⟨hInd,?_,?_⟩
  · rw [hSize,← hn]
    exact card_le_card inter_subset_left
  · rw [(projected_shortages (J := I) hImage hAdj 0).1]
    have hD := (projected_costs (J := I) hImage hAdj hCap).2
    change _ ≤ z.deficit at hD
    change 84 + z.deficit + z.lowExcess + (∑ v ∈ H \ I, (2 - bareContacts G (I ∩ H) v)) ≤ 5*I.card+26+0 at hAll
    omega

#print axioms maximum_window_of_original
end Erdos151.Order67.RankTwelveSupport
