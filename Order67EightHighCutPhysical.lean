import Order67BarePacking
import Order67EightHighCut
import Order67TriangleFreeAtlasEightComplete

/-! Transfer of ordinary independent nines to the eight-high atlas. -/

namespace Erdos151.Order67

open Finset SimpleGraph

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem eight_high_bare_atlas_label
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hH : H.card = 8) :
    ∃ (i : Fin 410) (e : Fin 8 ↪ Fin 67), univ.map e = H ∧
      ∀ x y, (atlasGraphOfRows (atlasLevel8Rows[i.val]?.getD #[])).Adj x y ↔ Bare G (e x) (e y) := by
  classical
  let e₀ : Fin 8 ≃ H :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hH)).symm
  let B : SimpleGraph (Fin 8) := {
    Adj x y := Bare G (e₀ x).val (e₀ y).val
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨z, hy, hx⟩ => h.2 ⟨z, hx, hy⟩⟩⟩
    loopless := ⟨fun _ h => G.irrefl h.1⟩ }
  have hTriangleFree : AtlasTriangleFree B := by
    intro x y z hxy hyz hzx
    change Bare G (e₀ x).val (e₀ y).val at hxy
    change Bare G (e₀ y).val (e₀ z).val at hyz
    change Bare G (e₀ z).val (e₀ x).val at hzx
    exact hxy.2 ⟨(e₀ z).val, hzx.1, hyz.1.symm⟩
  obtain ⟨A, hA, ⟨f⟩⟩ := atlasEightCover8 B hTriangleFree
  change A ∈ (List.finRange 410).map (fun i =>
    atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])) at hA
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hA
  let label := f.symm.toEquiv.trans e₀
  let e : Fin 8 ↪ Fin 67 := label.toEmbedding.trans (Function.Embedding.subtype (· ∈ H))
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

private theorem high_labeled_contacts {n : Nat}
    {G : SimpleGraph (Fin 67)} {B : SimpleGraph (Fin n)} [DecidableRel B.Adj]
    {e : Fin n ↪ Fin 67} (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y))
    (S : Finset (Fin n)) (y : Fin n) :
    (S.filter (B.Adj y)).card = bareContacts G (S.map e) (e y) := by
  classical
  unfold bareContacts
  rw [filter_map, card_map]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter, Function.comp_apply]
  exact and_congr_right (fun _ => hAdj y x)

private theorem high_labeled_neighbor_card {n : Nat}
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {B : SimpleGraph (Fin n)} [DecidableRel B.Adj] {e : Fin n ↪ Fin 67}
    (hImage : univ.map e = H) (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y)) (x : Fin n) :
    B.degree x = bareContacts G H (e x) := by
  classical
  have hN : B.neighborFinset x = univ.filter (B.Adj x) := by ext y; simp
  rw [← B.card_neighborFinset_eq_degree, hN, high_labeled_contacts hAdj univ x, hImage]

private theorem high_labeled_bare_degree {n : Nat}
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {B : SimpleGraph (Fin n)} [DecidableRel B.Adj] {e : Fin n ↪ Fin 67}
    (hImage : univ.map e = H) (hAdj : ∀ x y, B.Adj x y ↔ Bare G (e x) (e y)) (x : Fin n) :
    bareDegree G (e x) = bareContacts G (univ \ H) (e x) + B.degree x := by
  classical
  rw [high_labeled_neighbor_card hImage hAdj]
  simpa only [univ_inter, bareDegree, bareContacts] using
    (bareContacts_partition (G := G) (I := (univ : Finset (Fin 67))) (H := H) (e x)).symm

open Classical in
private theorem marked_capped_contact_sum {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    {u : Fin 67} (hu : u ∈ H \ I) (hI : G.IsIndepSet I) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5) :
    (∑ x ∈ univ \ I, min (bareContacts G I x) 2) + bareContacts G (I \ H) u +
        min 2 (bareContacts G (I ∩ H) u) ≤
      5 * (I \ H).card + (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) +
        (∑ y ∈ H \ I, min 2 (bareContacts G (I ∩ H) y)) + 2 := by
  let charge (y : Fin 67) := if y ∈ ({u} : Finset (Fin 67)) then bareContacts G (I \ H) y
    else 2 - bareContacts G (I ∩ H) y
  have hCap := bare_packing_marked_cap (H := H) {u} hI (fun x hx => hLow x (mem_sdiff.mp hx).2)
  change (∑ x ∈ I, bareDegree G x) + (∑ y ∈ H \ I, charge y) ≤ _ at hCap
  have hTerm (y : Fin 67) (hy : y ∈ H \ I) :
      min 2 (bareContacts G (I ∩ H) y) + (2 - bareContacts G (I ∩ H) y) = 2 := by omega
  have hBalance := sum_congr rfl hTerm
  rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm (H \ I).card] at hBalance
  have hCharge : (∑ y ∈ H \ I, charge y) + (2 - bareContacts G (I ∩ H) u) =
      (∑ y ∈ H \ I, (2 - bareContacts G (I ∩ H) y)) + bareContacts G (I \ H) u := by
    rw [← sum_erase_add _ _ hu, ← sum_erase_add _ _ hu]
    have hDifference : (∑ y ∈ (H \ I).erase u, charge y) =
        ∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y) := by
      exact sum_congr rfl fun y hy => by simp [charge, ne_of_mem_erase hy]
    have hU : charge u = bareContacts G (I \ H) u := by simp [charge]
    rw [hDifference, hU]
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
open Classical in
/-- Avoidance and retained neighborhoods would realize a forbidden eight-high atlas profile. -/
theorem eight_high_cut_of_physical_avoidance
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (hH : H.card = 8)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v ∧ bareDegree G v ≤ 7)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hOne : ∀ u ∈ H, ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I)
    (hPair : ∀ u ∈ H, ∀ v ∈ H, u ≠ v →
      ((¬ Bare G u v ∧ (3 ≤ bareContacts G (univ \ H) u ∨ 3 ≤ bareContacts G (univ \ H) v)) ∨
        (bareContacts G (univ \ H) u = 6 ∧ bareContacts G (univ \ H) v = 6)) →
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧ v ∉ I)
    (hRetain : ∀ u ∈ H, bareDegree G u = 7 →
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I ∧
        ((univ.filter (Bare G u)) \ I).card ≤ 2 ∧ (I \ (univ.filter (Bare G u))).card ≤ 4) : False := by
  obtain ⟨i, e, hImage, hAdj⟩ := eight_high_bare_atlas_label (G := G) hH
  let B := atlasGraphOfRows (n := 8) (atlasLevel8Rows[i.val]?.getD #[])
  change ∀ x y, B.Adj x y ↔ Bare G (e x) (e y) at hAdj
  let c (x : Fin 8) := bareContacts G (univ \ H) (e x)
  let select (I : Finset (Fin 67)) := (univ : Finset (Fin 8)).filter fun x => e x ∈ I
  have hSelected (I : Finset (Fin 67)) (x : Fin 8) : x ∈ select I ↔ e x ∈ I := by simp [select]
  have hMem (x : Fin 8) : e x ∈ H := by rw [← hImage]; exact mem_map.mpr ⟨x, mem_univ _, rfl⟩
  have hDegree (x : Fin 8) : bareDegree G (e x) = c x + B.degree x :=
    high_labeled_bare_degree (B := B) hImage hAdj x
  have hMap (I : Finset (Fin 67)) : (select I).map e = I ∩ H := by
    ext v
    constructor
    · intro hv
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
      exact mem_inter.mpr ⟨(hSelected I x).mp hx, hMem x⟩
    · intro hv
      obtain ⟨hxI, hxH⟩ := mem_inter.mp hv
      rw [← hImage] at hxH
      obtain ⟨x, _, hx⟩ := mem_map.mp hxH
      exact mem_map.mpr ⟨x, (hSelected I x).mpr (by rwa [hx]), hx⟩
  have hContact (I : Finset (Fin 67)) (y : Fin 8) :
      ((select I).filter (B.Adj y)).card = bareContacts G (I ∩ H) (e y) := by
    rw [high_labeled_contacts (B := B) (e := e) hAdj, hMap]
  have hCount (I : Finset (Fin 67)) (hI9 : I.card = 9) : (I \ H).card = 9 - (select I).card := by
    have hSize : (select I).card = (I ∩ H).card := by rw [← hMap, card_map]
    have hPart := card_sdiff_add_card_inter I H
    omega
  have hContactSum (I : Finset (Fin 67)) :
      (∑ y ∈ H \ I, min 2 (bareContacts G (I ∩ H) y)) =
        ∑ y ∈ univ \ select I, min 2 (((select I).filter (B.Adj y)).card) := by
    have hOutside : (univ \ select I).map e = H \ I := by
      rw [map_sdiff, hImage, hMap]
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [← hOutside, sum_map]
    exact sum_congr rfl fun y _ => by rw [hContact]
  have hSpokeSum (I : Finset (Fin 67)) :
      (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) = ∑ x ∈ select I, c x := by
    rw [← hMap, sum_map]
  have hRawBudget (I : Finset (Fin 67)) (hI9 : I.card = 9) : (∑ x ∈ I, bareDegree G x) ≤
      5 * (9 - (select I).card) + ∑ x ∈ select I, (c x + B.degree x) := by
    have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) fun x hx => hLow x (mem_sdiff.mp hx).2)
    have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left, ← hMap, sum_map] at hSplit
    simp_rw [hDegree] at hSplit
    rw [hCount I hI9] at hLowSum
    omega
  have hCandidate (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      EightHighProjectedCandidate B c (select I) := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hFloorI := hFloor I hI hI9
    have hExact := hRawBudget I hI9
    have hHighSum : (∑ x ∈ select I, (c x + B.degree x)) ≤ 7 * (select I).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := select I) fun x _ =>
        show c x + B.degree x ≤ 7 by rw [← hDegree]; exact (hHigh (e x) (hMem x)).2)
    have hWidth : 4 ≤ (select I).card := by omega
    have hInd : B.IsIndepSet (select I) := by
      intro x hx y hy _ hxy
      have hBare := (hAdj x y).mp hxy
      exact hI ((hSelected I x).mp hx) ((hSelected I y).mp hy) hBare.1.ne hBare.1
    have hEffective := effective_sum_le_capped_high_contacts (H := H) hI
    have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) fun x hx => hLow x (mem_sdiff.mp hx).2)
    have hContactReversed : (∑ y ∈ H \ I, min (bareContacts G (I ∩ H) y) 2) =
        ∑ y ∈ univ \ select I, min 2 (((select I).filter (B.Adj y)).card) := by
      rw [← hContactSum I]
      exact sum_congr rfl fun y _ => min_comm _ _
    rw [hCount I hI9] at hLowSum
    rw [hSpokeSum, hContactReversed] at hEffective
    refine ⟨hWidth, hInd, ?_⟩
    unfold eightHighProjectedEffectiveCap
    omega
  refine eight_high_atlas_projected_profile_impossible i c ?_
  change EightHighProjectedProfile B c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨hSpokes (e x) (hMem x), by rw [← hDegree]; exact (hHigh (e x) (hMem x)).1,
      by rw [← hDegree]; exact (hHigh (e x) (hMem x)).2⟩
  · intro x
    obtain ⟨I, hI, hI9, huI⟩ := hOne (e x) (hMem x)
    exact ⟨select I, hCandidate I hI hI9, fun h => huI ((hSelected I x).mp h)⟩
  · intro x y hne hRequired
    have hReq : (¬ Bare G (e x) (e y) ∧ (3 ≤ c x ∨ 3 ≤ c y)) ∨ (c x = 6 ∧ c y = 6) := by
      unfold EightHighPairAvoidanceRequired at hRequired
      rw [hAdj] at hRequired
      exact hRequired
    obtain ⟨I, hI, hI9, hxI, hyI⟩ := hPair (e x) (hMem x) (e y) (hMem y)
      (fun he => hne (e.injective he)) hReq
    exact ⟨select I, hCandidate I hI hI9, fun h => hxI ((hSelected I x).mp h),
      fun h => hyI ((hSelected I y).mp h)⟩
  · intro x hx7
    have hxGrade : bareDegree G (e x) = 7 := (hDegree x).trans hx7
    obtain ⟨I, hI, hI9, hxI, hLost, hNew⟩ := hRetain (e x) (hMem x) hxGrade
    refine ⟨select I, hCandidate I hI hI9, fun h => hxI ((hSelected I x).mp h), ?_⟩
    let A := univ.filter (Bare G (e x))
    let T := H.filter (Bare G (e x))
    let j := (select I).card
    let t := ((select I).filter (B.Adj x)).card
    let q := 5 - t
    have hACard : A.card = 7 := hxGrade
    have hAKeep := card_sdiff_add_card_inter A I
    have hAContact : (A ∩ I).card = bareContacts G I (e x) := by
      have hEq : A ∩ I = I.filter (Bare G (e x)) := by ext v; simp [A, and_comm]
      exact congrArg Finset.card hEq
    have hTCard : T.card = B.degree x := (high_labeled_neighbor_card (B := B) (e := e) hImage hAdj x).symm
    have hTKeep : (T ∩ I).card = t := by
      have hEq : T ∩ I = (I ∩ H).filter (Bare G (e x)) := by ext v; simp [T]; tauto
      rw [hEq]
      exact (hContact I x).symm
    have hTLost : (T \ I).card ≤ (A \ I).card := card_le_card (by
      intro v hv
      obtain ⟨hvT, hvI⟩ := mem_sdiff.mp hv
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hvT).2⟩, hvI⟩)
    have hTPart := card_sdiff_add_card_inter T I
    have hGain : j - t ≤ (I \ A).card := by
      have hEq : (I ∩ H) ∩ A = T ∩ I := by ext v; simp [A, T]; tauto
      have hPart := card_sdiff_add_card_inter (I ∩ H) A
      have hCardJ : (I ∩ H).card = j := by rw [← hMap I, card_map]
      rw [hEq, hTKeep, hCardJ] at hPart
      have hCard : ((I ∩ H) \ A).card ≤ (I \ A).card := card_le_card (by
        intro v hv
        exact mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hv).1).1, (mem_sdiff.mp hv).2⟩)
      change ((I ∩ H) \ A).card + t = j at hPart
      omega
    have hQPart : bareContacts G (I \ H) (e x) + t = bareContacts G I (e x) := by
      change bareContacts G (I \ H) (e x) + ((select I).filter (B.Adj x)).card = bareContacts G I (e x)
      rw [hContact I x]
      exact bareContacts_partition (I := I) (H := H) (G := G) (e x)
    have hQ : q ≤ bareContacts G (I \ H) (e x) := by
      change (A \ I).card ≤ 2 at hLost
      dsimp only [q]
      omega
    have hQSpoke : q ≤ c x := hQ.trans (card_le_card (filter_subset_filter (Bare G (e x)) (by
      intro y hy
      exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy).2⟩)))
    have hQLow : q ≤ 9 - j := by
      have hLowCap : bareContacts G (I \ H) (e x) ≤ (I \ H).card := card_filter_le _ _
      have hCountI := hCount I hI9
      change (I \ H).card = 9 - j at hCountI
      omega
    have hFloorI := hFloor I hI hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ (e x), hxI⟩)
    have hRawCap := hRawBudget I hI9
    have hMarked := marked_capped_contact_sum (mem_sdiff.mpr ⟨hMem x, hxI⟩) hI hLow
    rw [hCount I hI9, hSpokeSum, hContactSum, ← hContact I x] at hMarked
    change B.degree x - t ≤ 2 ∧ j - t ≤ 4 ∧ q ≤ c x ∧ q ≤ 9 - j ∧
      52 + (t + q - 2) ≤ 5 * (9 - j) + (∑ y ∈ select I, (c y + B.degree y)) ∧
      52 + q + min 2 t ≤ eightHighProjectedEffectiveCap B c (select I) + 2
    unfold eightHighProjectedEffectiveCap
    change (A \ I).card ≤ 2 at hLost
    change (I \ A).card ≤ 4 at hNew
    change _ ≤ 5 * (9 - j) + (∑ y ∈ select I, (c y + B.degree y)) at hRawCap
    change _ + _ + min 2 t ≤ 5 * (9 - j) + (∑ y ∈ select I, c y) + _ + 2 at hMarked
    exact ⟨by omega, hGain.trans hNew, hQSpoke, hQLow, by omega, by omega⟩

#print axioms eight_high_cut_of_physical_avoidance

end Erdos151.Order67
