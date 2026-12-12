import Order67ThirteenHighTwelveSupportProjection

/-! A necessary labelled support for every genuine zero-mark bare row of grade at least seven. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

def floorAt (n : ℕ) : ℕ := match n with
  | 9 => 52 | 10 => 63 | 11 => 74 | 12 => 84 | _ => 0

def BareWindow (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → ℕ)
    (i : Fin 13) (b : ℕ) : Prop :=
  ∃ (S : Finset (Fin 13)) (n : ℕ), AtlasIndependentMask F S ∧ i ∉ S ∧
    9 ≤ n ∧ n ≤ 12 ∧ b ≤ n ∧ S.card ≤ n ∧
    (n = 12 → 4 ≤ (S.filter (fun j => contacts F univ j = 1 ∧ 8 ≤ cap j)).card) ∧
    let u := n-b
    let t := contacts F S i
    let q := b-u-t
    contacts F univ i ≤ t+u ∧ S.card ≤ t+2*u ∧ q ≤ n-S.card ∧
    (floorAt n - 5*n) + (∑ j ∈ univ \ S, (contacts F S j - 2)) + ((b-u) - max 2 t) ≤
      ∑ j ∈ S, (cap j - 5) ∧
    floorAt n + (∑ j ∈ S, (7 - (cap j - contacts F univ j))) + max q (2-t) +
      (∑ j ∈ (univ \ S).erase i, (2 - contacts F S j)) ≤ 5*n + 26

theorem bare_window_of_original {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67} {cap : Fin 13 → ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hHigh : ∀ y ∈ H, 5 ≤ bareDegree G y) (hSp : ∀ y ∈ H, spokes G H y ≤ 7)
    (hFour : ∀ J : Finset (Fin 67), G.IsIndepSet J → J.card = 12 →
      4 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 7)).card)
    (hImage : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    (hCap : ∀ i, bareDegree G (e i) ≤ cap i) (i : Fin 13) (hb : 7 ≤ bareDegree G (e i)) :
    BareWindow F cap i (bareDegree G (e i)) := by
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
  have hMark : z.markCount = 0 := by
    have hEmpty : z.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun y hy => by
      obtain ⟨hyH,hy8⟩ := mem_filter.mp hy
      have := hSp y hyH
      omega)
    simp [LocalEndpoint.Endpoint.markCount,hEmpty]
  rw [hMark,Nat.add_zero] at hMiss
  have hF : floorAt z.J.card = z.floor := rfl
  refine ⟨S,z.J.card,hInd,fun h => hiJ (mem_filter.mp h).2,hn9,hn12,by omega,?_,?_,?_⟩
  · rw [hWidth]
    exact card_le_card inter_subset_left
  · intro hn
    exact projected_maximum_leaves hImage hAdj hCap (hFour _ z.independent hn)
  · dsimp only
    rw [hSteps,ht.1,ht.2,hWidth,hF]
    refine ⟨hOld,hGrowth,hLow,?_,?_⟩
    · change _ + (∑ j ∈ univ \ selectedLabels e z.J, (((selectedLabels e z.J).filter (F.Adj j)).card - 2)) + _ ≤ _
      rw [hEx]
      exact hRaw.trans hC
    · rw [hQ]
      exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hD _) _) _).trans hMiss

#print axioms bare_window_of_original
end Erdos151.Order67.RankTwelveSupport
