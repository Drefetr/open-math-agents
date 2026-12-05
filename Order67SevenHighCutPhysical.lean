import Order67BarePacking
import Order67SevenHighCut
import Order67TriangleFreeAtlasEightComplete

/-! Transfer of the physical seven-high cut to the checked atlas candidates. -/

namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxHeartbeats 1000000 in
private theorem seven_high_bare_atlas_label
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hH : H.card = 7) :
    ∃ (i : Fin 107) (e : Fin 7 ↪ Fin 67),
      univ.map e = H ∧
      ∀ x y, (atlasGraphOfRows (atlasLevel7Rows[i.val]?.getD #[])).Adj x y ↔
        Bare G (e x) (e y) := by
  classical
  let e₀ : Fin 7 ≃ H :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hH)).symm
  let B : SimpleGraph (Fin 7) := {
    Adj x y := Bare G (e₀ x).val (e₀ y).val
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨z, hy, hx⟩ => h.2 ⟨z, hx, hy⟩⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hTriangleFree : AtlasTriangleFree B := by
    intro x y z hxy hyz hzx
    change Bare G (e₀ x).val (e₀ y).val at hxy
    change Bare G (e₀ y).val (e₀ z).val at hyz
    change Bare G (e₀ z).val (e₀ x).val at hzx
    exact hxy.2 ⟨(e₀ z).val, hzx.1, hyz.1.symm⟩
  obtain ⟨A, hA, ⟨f⟩⟩ := atlasEightCover7 B hTriangleFree
  change A ∈ (List.finRange 107).map (fun i =>
    atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])) at hA
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  let label := f.symm.toEquiv.trans e₀
  let e : Fin 7 ↪ Fin 67 := label.toEmbedding.trans (Function.Embedding.subtype (· ∈ H))
  refine ⟨i, e, ?_, ?_⟩
  · ext v
    constructor
    · intro hv
      obtain ⟨x, _, hx⟩ := mem_map.mp hv
      rw [← hx]
      exact (label x).property
    · intro hv
      refine mem_map.mpr ⟨label.symm ⟨v, hv⟩, mem_univ _, ?_⟩
      change (label (label.symm ⟨v, hv⟩)).val = v
      rw [Equiv.apply_symm_apply]
  · intro x y
    exact (f.symm.map_rel_iff (a := x) (b := y)).symm

private theorem seven_high_labeled_contacts
    {G : SimpleGraph (Fin 67)} {B : SimpleGraph (Fin 7)} [DecidableRel B.Adj]
    {e : Fin 7 ↪ Fin 67} (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y))
    (S : Finset (Fin 7)) (y : Fin 7) :
    (S.filter (B.Adj y)).card = bareContacts G (S.map e) (e y) := by
  classical
  unfold bareContacts
  rw [filter_map, card_map]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, Function.comp_apply]
  exact and_congr_right (fun _ => hAdj y x)

private theorem seven_high_labeled_bare_degree
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {B : SimpleGraph (Fin 7)} [DecidableRel B.Adj] {e : Fin 7 ↪ Fin 67}
    (hImage : univ.map e = H) (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y)) (x : Fin 7) :
    bareDegree G (e x) = bareContacts G (univ \ H) (e x) + B.degree x := by
  classical
  have hN : B.neighborFinset x = univ.filter (B.Adj x) := by
    ext y
    simp
  have hDegree : B.degree x = bareContacts G H (e x) := by
    rw [← B.card_neighborFinset_eq_degree, hN, seven_high_labeled_contacts hAdj univ x, hImage]
  rw [hDegree]
  simpa only [univ_inter, bareDegree, bareContacts] using
    (bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) (e x)).symm

private theorem seven_high_physical_nine_candidate
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    {B : SimpleGraph (Fin 7)} [DecidableRel B.Adj] {e : Fin 7 ↪ Fin 67}
    (hImage : univ.map e = H) (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y))
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (hHigh : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hFloor : 52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    ∃ S ∈ sevenHighProjectionCandidates B, ∀ x, x ∈ S ↔ e x ∈ I := by
  classical
  let S := (univ : Finset (Fin 7)).filter fun x => e x ∈ I
  have hSelected (x : Fin 7) : x ∈ S ↔ e x ∈ I := by simp [S]
  have hInHigh (x : Fin 7) : e x ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨x, mem_univ _, rfl⟩
  have hMap : S.map e = I ∩ H := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
      exact mem_inter.mpr ⟨(hSelected x).mp hx, hInHigh x⟩
    · intro hv
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hv
      rw [← hImage] at hxH
      obtain ⟨x, _, hx⟩ := mem_map.mp hxH
      exact mem_map.mpr ⟨x, (hSelected x).mpr (by rwa [hx]), hx⟩
  have hOutside : (univ \ S).map e = H \ I := by
    rw [map_sdiff, hImage, hMap]
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  have hSCard : S.card = (I ∩ H).card := by rw [← hMap, card_map]
  have hPart := card_sdiff_add_card_inter I H
  have hLowCard : (I \ H).card = 9 - S.card := by omega
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := I \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2))
  have hHighSum : (∑ v ∈ I ∩ H, bareDegree G v) ≤ 7 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := I ∩ H) (fun v hv => hHigh v (mem_inter.mp hv).2))
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hWidth : 4 ≤ S.card := by omega
  have hSpokeSum : (∑ v ∈ I ∩ H, bareContacts G (univ \ H) v) ≤
      ∑ x ∈ S, min 6 (7 - B.degree x) := by
    rw [← hMap, sum_map]
    apply sum_le_sum
    intro x _
    have hGrade := hHigh (e x) (hInHigh x)
    have hDegree := seven_high_labeled_bare_degree hImage hAdj x
    exact le_min (hSpokes (e x) (hInHigh x)) (by omega)
  have hContactSum : (∑ y ∈ H \ I, min (bareContacts G (I ∩ H) y) 2) =
      ∑ y ∈ univ \ S, min 2 ((S.filter (B.Adj y)).card) := by
    rw [← hOutside, sum_map]
    apply sum_congr rfl
    intro y _
    rw [← hMap, ← seven_high_labeled_contacts hAdj S y, min_comm]
  have hEffective := effective_sum_le_capped_high_contacts (H := H) hI
  have hCap : 52 ≤ sevenHighProjectedEffectiveCap B S := by
    unfold sevenHighProjectedEffectiveCap
    rw [hContactSum] at hEffective
    rw [hLowCard] at hLowSum
    omega
  have hInd : B.IsIndepSet S := by
    intro x hx y hy _ hxy
    have hBare := (hAdj x y).mp hxy
    exact hI ((hSelected x).mp hx) ((hSelected y).mp hy) hBare.1.ne hBare.1
  refine ⟨S, ?_, hSelected⟩
  unfold sevenHighProjectionCandidates
  exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hWidth, hInd, hCap⟩

/-- Maximum nine-sets avoiding the prescribed highs would realize an excluded atlas profile. -/
theorem seven_high_cut_of_physical_avoidance
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hH : H.card = 7)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v ∧ bareDegree G v ≤ 7)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hOne : ∀ u ∈ H, ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I)
    (hPair : ∀ u ∈ H, ∀ v ∈ H, u ≠ v → ¬ Bare G u v →
      (3 ≤ bareContacts G (univ \ H) u ∨ 3 ≤ bareContacts G (univ \ H) v) →
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ v ∉ I) : False := by
  classical
  obtain ⟨i, e, hImage, hAdj⟩ := seven_high_bare_atlas_label (G := G) hH
  let B := atlasGraphOfRows (n := 7) (atlasLevel7Rows[i.val]?.getD #[])
  have hMem (x : Fin 7) : e x ∈ H := by
    rw [← hImage]
    exact mem_map.mpr ⟨x, mem_univ _, rfl⟩
  have hGrade (x : Fin 7) (hx : B.degree x ≤ 3) : 3 ≤ bareContacts G (univ \ H) (e x) := by
    have hDegree := seven_high_labeled_bare_degree (B := B) hImage hAdj x
    have hLower := (hHigh (e x) (hMem x)).1
    omega
  refine seven_high_atlas_projected_avoidance_impossible i ?_
  change SevenHighProjectedAvoidance B
  unfold SevenHighProjectedAvoidance
  constructor
  · intro x
    obtain ⟨I, hI, hI9, hx⟩ := hOne (e x) (hMem x)
    obtain ⟨S, hS, hSelect⟩ := seven_high_physical_nine_candidate (B := B) hImage hAdj
      hLow (fun v hv => (hHigh v hv).2) hSpokes hI hI9 (hFloor I hI hI9)
    exact ⟨S, hS, fun h => hx ((hSelect x).mp h)⟩
  · intro x y hNe hMiss hSmall
    obtain ⟨I, hI, hI9, hx, hy⟩ := hPair (e x) (hMem x) (e y) (hMem y)
      (fun he => hNe (e.injective he)) (fun h => hMiss ((hAdj x y).mpr h))
      (hSmall.imp (hGrade x) (hGrade y))
    obtain ⟨S, hS, hSelect⟩ := seven_high_physical_nine_candidate (B := B) hImage hAdj
      hLow (fun v hv => (hHigh v hv).2) hSpokes hI hI9 (hFloor I hI hI9)
    exact ⟨S, hS, fun h => hx ((hSelect x).mp h), fun h => hy ((hSelect y).mp h)⟩

#print axioms seven_high_cut_of_physical_avoidance

end Erdos151.Order67
