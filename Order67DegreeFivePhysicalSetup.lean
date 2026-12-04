import Order67DegreeFiveRootedAmbient
import Order67TwelveAnchorFloor

/-! Build the rooted degree-five data from an order-67 graph and its lower local floors. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- The order-67 graph supplies the physical highs, the centered grade-ten
label, and an ordinary local XII. Only the floors at nine through eleven
are inputs to this setup. -/
theorem degree_five_order67_actual_ambient {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (H : Finset (Fin 67)) (hH : H.card = 14)
    (hHighSet : ∀ v, v ∈ H ↔ 6 ≤ bareDegree G v)
    {x : Fin 67} (hTen : bareDegree G x = 10) (hAlpha : G.indepNum = 12)
    (hWidth : ∀ v ∈ H, bareContacts G H v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 10)
    (hMark : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 7)
    (hNoTD : ∀ v ∈ H, bareDegree G v = 10 → bareContacts G (univ \ H) v ≤ 5)
    (hLowerFloor : ∀ J : Finset (Fin 67), G.IsIndepSet J → OrdinaryLocal G J →
      let pack := ∑ z ∈ univ \ J, min (bareContacts G J z) 2
      (J.card = 9 → 52 ≤ pack) ∧ (J.card = 10 → 63 ≤ pack) ∧ (J.card = 11 → 74 ≤ pack)) :
    ∃ (e : Fin 14 ↪ Fin 67) (K : Finset (Fin 67)),
      univ.map e = H ∧ e 13 = x ∧ DegreeSixAmbient G e (degreeFiveRootedLabel G e) ∧
      (∀ i, ((degreeFiveRootedLabel G e).neighbors i).card ≤ 5) ∧
      (∀ i, (degreeFiveRootedLabel G e).grade i ≤ 10) ∧
      (∀ i, (degreeFiveRootedLabel G e).spokes i ≤ 7) ∧
      (∀ i, (degreeFiveRootedLabel G e).grade i = 10 → (degreeFiveRootedLabel G e).spokes i ≤ 5) ∧
      (degreeFiveRootedLabel G e).grade 13 = 10 ∧
      G.IsIndepSet K ∧ OrdinaryLocal G K ∧ K.card = 12 := by
  classical
  have hx : x ∈ H := (hHighSet x).mpr (by omega)
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    have h : ¬ 6 ≤ bareDegree G z := fun hl => hz ((hHighSet z).mpr hl)
    omega
  have hMax (K : Finset (Fin 67)) (hInd : G.IsIndepSet K) : K.card ≤ 12 :=
    hInd.card_le_indepNum.trans_eq hAlpha
  obtain ⟨e, hMap, hxName, hAmbient, hRoot⟩ := degree_five_rooted_ambient_exists
    H hH hx hTen (hWidth x hx) (hNoTD x hx hTen) hLow hMax (fun J hInd hLocal =>
      ⟨(hLowerFloor J hInd hLocal).1, (hLowerFloor J hInd hLocal).2.1,
        (hLowerFloor J hInd hLocal).2.2, effective_floor_at_local_twelve hG hNo14 hInd hLocal⟩)
  have hMember (i : Fin 14) : e i ∈ H := hMap ▸ mem_map.mpr ⟨i, mem_univ _, rfl⟩
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  obtain ⟨K, m, hInd, hLocal, hChain⟩ := exists_ordinary_local_after_adjacency_enlargements hI.isIndepSet
  have hK : K.card = 12 := by
    have hEnlarged := (enlargement_chain_bounds hChain.toEnlargementChain).1
    have hSize := hI.card_eq.trans hAlpha
    have hBound := hMax K hInd
    omega
  refine ⟨e, K, hMap, hxName, hAmbient, ?_, ?_, ?_, ?_, hRoot, hInd, hLocal, hK⟩
  · intro i
    rw [hAmbient.high_degree_eq, hMap]
    exact hWidth (e i) (hMember i)
  · intro i
    rw [← hAmbient.labelGrade]
    exact hGrade (e i) (hMember i)
  · intro i
    rw [← hAmbient.spokes, hMap]
    exact hMark (e i) (hMember i)
  · intro i hi
    rw [← hAmbient.spokes, hMap]
    exact hNoTD (e i) (hMember i) ((hAmbient.labelGrade i).trans hi)

end Erdos151.Order67
