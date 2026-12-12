import Order67ThirteenHighTwelveLabeledBareWindow
import Order67ThirteenHighTwelvePositiveMaximumWidth

/-! Labelled endpoint and maximum budgets in the original graph with isolated eight-spoke marks. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem projected_mark_inter {e : Fin 13 ↪ Fin 67} {H J M : Finset (Fin 67)}
    (hImage : univ.map e = H) (hM : M ⊆ H) :
    (selectedLabels e J ∩ selectedLabels e M).card = (J ∩ M).card := by
  have hSet : selectedLabels e J ∩ selectedLabels e M = selectedLabels e (J ∩ M) := by
    ext i
    simp [selectedLabels]
  have hSub : J ∩ M ⊆ H := inter_subset_right.trans hM
  rw [hSet,← card_map (f := e),RankTenJoint.selectedLabels_map hImage,inter_eq_left.mpr hSub]

def PositiveBareWindow (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → Nat)
    (M : Finset (Fin 13)) (i : Fin 13) (b : Nat) : Prop :=
  ∃ (S : Finset (Fin 13)) (n : ℕ), AtlasIndependentMask F S ∧ i ∉ S ∧
    9 ≤ n ∧ n ≤ 12 ∧ b ≤ n ∧ S.card ≤ n ∧
    let u := n-b
    let t := contacts F S i
    let q := b-u-t
    contacts F univ i ≤ t+u ∧ S.card ≤ t+2*u ∧ q ≤ n-S.card ∧
    (floorAt n - 5*n) + (∑ j ∈ univ \ S, (contacts F S j - 2)) + ((b-u) - max 2 t) ≤
      ∑ j ∈ S, (cap j - 5) ∧
    floorAt n + (∑ j ∈ S, (7 - (cap j - contacts F univ j))) + max q (2-t) +
      (∑ j ∈ (univ \ S).erase i, (2 - contacts F S j)) ≤ 5*n + 26 + (S ∩ M).card

theorem positive_bare_window_of_original {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67} {cap : Fin 13 → ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCap : ∀ i, bareDegree G (e i) ≤ cap i) (i : Fin 13) (hb : 7 ≤ bareDegree G (e i)) :
    PositiveBareWindow F cap (selectedLabels e (H.filter (fun z => spokes G H z = 8))) i (bareDegree G (e i)) := by
  have hiH : e i ∈ H := hImage ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨z⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) (e i))
  let S := selectedLabels e z.J
  obtain ⟨hn9,hn12,hSize,hiJ,hOld,hGrowth,hLow,hRaw,hMiss⟩ :=
    z.bare_row_support_bounds ctx hH hAlpha hHigh hiH hb
  obtain ⟨hInd,hWidth⟩ := RankTenJoint.labeled_selected_shape hImage hAdj z.independent
  change S.card = z.width at hWidth
  have ht := projected_contacts (J := z.J) hImage hAdj i
  have hEx := RankTenJoint.labeled_bare_high_excess (J := z.J) hImage hAdj
  have hQ := (projected_shortages (J := z.J) hImage hAdj i).2
  have ⟨hC,hD⟩ := projected_costs (J := z.J) hImage hAdj hCap
  have hSteps : z.J.card - bareDegree G (e i) = z.steps := by omega
  have hMark : (S ∩ selectedLabels e (H.filter (fun z => spokes G H z = 8))).card = z.markCount :=
    projected_mark_inter hImage (filter_subset _ _)
  have hF : floorAt z.J.card = z.floor := rfl
  refine ⟨S,z.J.card,hInd,fun h => hiJ (mem_filter.mp h).2,hn9,hn12,by omega,?_,?_⟩
  · rw [hWidth]
    exact card_le_card inter_subset_left
  · dsimp only
    rw [hSteps,ht.1,ht.2,hWidth,hF,hMark]
    refine ⟨hOld,hGrowth,hLow,?_,?_⟩
    · change _ + (∑ j ∈ univ \ selectedLabels e z.J, (((selectedLabels e z.J).filter (F.Adj j)).card - 2)) + _ ≤ _
      rw [hEx]
      exact hRaw.trans hC
    · rw [hQ]
      exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hD _) _) _).trans hMiss

def PositiveMaximumWindow (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → Nat)
    (M S : Finset (Fin 13)) : Prop :=
  AtlasIndependentMask F S ∧ 6 ≤ S.card ∧ S.card ≤ 12 ∧
  2*M.card ≤ 2+3*(S ∩ M).card ∧ 68+4*M.card ≤ 12*S.card+3*(S ∩ M).card ∧
  (∑ i ∈ S, (7-(cap i-contacts F univ i))) + (∑ i ∈ univ \ S, (2-contacts F S i)) ≤ 2+(S ∩ M).card

theorem positive_maximum_window_of_original {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67} {cap : Fin 13 → Nat}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : AfterIsolation.Conclusion G H) (hI : G.IsIndepSet I) (hn : I.card = 12)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCap : ∀ i, bareDegree G (e i) ≤ cap i) :
    PositiveMaximumWindow F cap (selectedLabels e (H.filter fun z => spokes G H z = 8)) (selectedLabels e I) := by
  let z : LocalEndpoint.Endpoint G H I :=
    ⟨I,0,hI,ordinary_local_of_maximum_independent hI (hn.trans ha.symm),.refl I⟩
  let M := H.filter (fun x => spokes G H x = 8)
  have hSub : M ⊆ H := filter_subset _ _
  have hM : (selectedLabels e M).card = M.card := by
    rw [← card_map (f := e),RankTenJoint.selectedLabels_map hImage,inter_eq_left.mpr hSub]
  have hK := projected_mark_inter (J := I) hImage hSub
  obtain ⟨hInd,hWidth⟩ := RankTenJoint.labeled_selected_shape hImage hAdj hI
  obtain ⟨hk,hw,h6,_⟩ := AfterIsolation.positive_maximum_width_and_marks ctx hH ha h hI hn
  have hW : (I ∩ H).card ≤ 12 := (card_le_card inter_subset_left).trans_eq hn
  have hAll := z.all_high_shortages ctx hH
  have hf : z.floor = 84 := by simp [LocalEndpoint.Endpoint.floor,z,hn]
  rw [hf] at hAll
  change 84 + z.deficit + z.lowExcess + (∑ v ∈ H \ I, (2-bareContacts G (I ∩ H) v)) ≤
    5*I.card+26+(I ∩ M).card at hAll
  have hD := (projected_costs (J := I) hImage hAdj hCap).2
  change _ ≤ z.deficit at hD
  change PositiveMaximumWindow F cap (selectedLabels e M) (selectedLabels e I)
  unfold PositiveMaximumWindow
  rw [hM,hK,hWidth,(projected_shortages (J := I) hImage hAdj 0).1]
  refine ⟨hInd,h6,hW,hk,hw,?_⟩
  omega

#print axioms projected_mark_inter
#print axioms positive_bare_window_of_original
#print axioms positive_maximum_window_of_original
end Erdos151.Order67.RankTwelveSupport
