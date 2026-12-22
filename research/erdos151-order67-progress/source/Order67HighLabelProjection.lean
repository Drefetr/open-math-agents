import Order67HighRowProjection

/-! Translating the ambient terminal budgets to a fixed labeling of the
fourteen highs. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

noncomputable def highLabels (e : Fin 14 ↪ Fin n) (K : Finset (Fin n)) : Finset (Fin 14) := by
  classical
  exact univ.filter fun i => e i ∈ K

@[simp] theorem mem_highLabels (e : Fin 14 ↪ Fin n) (K : Finset (Fin n)) (i : Fin 14) :
    i ∈ highLabels e K ↔ e i ∈ K := by
  classical
  simp [highLabels]

open Classical in
theorem highLabels_map (e : Fin 14 ↪ Fin n) (K : Finset (Fin n)) :
    (highLabels e K).map e = K ∩ univ.map e := by
  ext v
  simp only [mem_map, mem_highLabels, mem_inter, mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, i, rfl⟩
  · rintro ⟨hv, i, rfl⟩
    exact ⟨i, hv, rfl⟩

open Classical in
/-- All high crossings can be read on the labeled bare graph. -/
theorem bareContacts_map_high_labels
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (S : Finset (Fin 14)) (i : Fin 14) :
    bareContacts G (S.map e) (e i) = (S ∩ neighbors i).card := by
  unfold bareContacts
  rw [filter_map, card_map]
  apply congrArg Finset.card
  ext j
  simp [hBare]

open Classical in
/-- The ambient enlargement inequalities also hold when every selected,
retained, and omitted high is represented by its label. -/
theorem labelled_high_terminal_budgets
    (e : Fin 14 ↪ Fin n) (neighbors : Fin 14 → Finset (Fin 14))
    (grade spokes : Fin 14 → Nat) {I K : Finset (Fin n)} {x : Fin 14} {m F : Nat}
    (hBare : ∀ i j, j ∈ neighbors i ↔ Bare G (e i) (e j))
    (hGrade : ∀ i, bareDegree G (e i) = grade i)
    (hSpoke : ∀ i, bareContacts G (univ \ univ.map e) (e i) = spokes i)
    (hReach : m < I.card) (hOld : ∀ z, z ∈ I ↔ Bare G (e x) z)
    (hInd : G.IsIndepSet K) (hChain : OrdinaryEnlargementChain G I K m)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hSpokes : ∀ i, spokes i ≤ 8)
    (hFloor : F ≤ ∑ z ∈ univ \ K, min (bareContacts G K z) 2) :
    let S := highLabels e K
    let p := (neighbors x ∩ S).card
    let off := (univ \ S).erase x
    K.card = I.card + m ∧ x ∉ S ∧
      (∀ i ∈ S, ∀ j ∈ S, j ∉ neighbors i) ∧
      (neighbors x).card ≤ p + m ∧ S.card ≤ p + 2 * m ∧
      F + (I.card - m - 2) + (∑ j ∈ off, ((S ∩ neighbors j).card - 2)) ≤
        5 * (I.card + m - S.card) + (∑ j ∈ S, grade j) ∧
      F + (I.card - m - p) + (∑ j ∈ S, (8 - spokes j)) +
        (∑ j ∈ off, (2 - (S ∩ neighbors j).card)) ≤ 5 * (I.card + m) + 28 + S.card := by
  let H := (univ : Finset (Fin 14)).map e
  let S := highLabels e K
  let off := (univ \ S).erase x
  have hMember : e x ∈ H := mem_map.mpr ⟨x, mem_univ x, rfl⟩
  have hCard : H.card = 14 := by simp [H]
  have hSpokeH (i : Fin 14) : bareContacts G (univ \ H) (e i) = spokes i := hSpoke i
  have hSpokeBound (z : Fin n) (hz : z ∈ H) : bareContacts G (univ \ H) z ≤ 8 := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    change bareContacts G (univ \ univ.map e) (e i) ≤ 8
    rw [hSpoke]
    exact hSpokes i
  have hSelected : S.map e = K ∩ H := highLabels_map e K
  have hOldSelected : (neighbors x).map e = I ∩ H := by
    have hOldLabel : neighbors x = highLabels e I := by
      ext i
      exact (hBare x i).trans (((hOld (e i))).symm.trans (mem_highLabels e I i).symm)
    rw [hOldLabel, highLabels_map]
  have hBoth : (neighbors x ∩ S).map e = (I ∩ H) ∩ K := by
    rw [map_inter, hOldSelected, hSelected]
    ext i
    simp only [mem_inter]
    tauto
  have hOutside : off.map e = (H \ (K ∩ H)).erase (e x) := by
    rw [show off = (univ \ S).erase x by rfl, map_erase, Finset.map_sdiff, hSelected]
  have hIndLabels (i : Fin 14) (hi : i ∈ S) (j : Fin 14) (hj : j ∈ S) : j ∉ neighbors i := by
    intro h
    have hEdge := (hBare i j).mp h
    exact hInd ((mem_highLabels e K i).mp hi) ((mem_highLabels e K j).mp hj) hEdge.1.ne hEdge.1
  obtain ⟨hSize, hxOut, hRetains, hWidth, hRaw, hMarked⟩ :=
    terminal_high_row_budgets hMember hCard hReach (fun z hz => (hOld z).mp hz)
      hInd hChain hLow hSpokeBound hFloor
  have hLowCard : (K \ H).card = I.card + m - S.card := by
    have hPart := card_inter_add_card_sdiff K H
    rw [← hSelected, card_map] at hPart
    omega
  have hRawLabel :
      F + (I.card - m - 2) + (∑ j ∈ off, ((S ∩ neighbors j).card - 2)) ≤
        5 * (I.card + m - S.card) + (∑ j ∈ S, grade j) := by
    rw [hLowCard, ← hOutside, ← hSelected, sum_map, sum_map] at hRaw
    simpa only [Function.Embedding.coeFn_mk, hGrade, bareContacts_map_high_labels e neighbors hBare] using hRaw
  have hMarkLabel :
      F + (I.card - m - (neighbors x ∩ S).card) + (∑ j ∈ S, (8 - spokes j)) +
        (∑ j ∈ off, (2 - (S ∩ neighbors j).card)) ≤ 5 * (I.card + m) + 28 + S.card := by
    rw [← hBoth, card_map, ← hOutside, ← hSelected, card_map, hSize, sum_map, sum_map] at hMarked
    simpa only [Function.Embedding.coeFn_mk, hSpokeH, bareContacts_map_high_labels e neighbors hBare] using hMarked
  rw [← hBoth, ← hSelected, card_map, card_map] at hWidth
  rw [← hBoth, ← hOldSelected, card_map, card_map] at hRetains
  exact ⟨hSize, fun h => hxOut ((mem_highLabels e K x).mp h), hIndLabels,
    hRetains, hWidth, hRawLabel, hMarkLabel⟩

end Erdos151.Order67
