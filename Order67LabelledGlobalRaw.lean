import Order67SoleIsolateDegreeSixAmbient

/-! A global XII raw budget with arbitrary labeled high-grade bounds. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- Any actual independent local XII supplies an independent high support,
of width at most twelve, satisfying the projected omitted-high raw budget. -/
theorem degreeSix_global_cap_raw_budget {L : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    {K : Finset (Fin n)} (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hSize : K.card = 12) (bound : Fin 14 → Nat) (hBound : ∀ i, L.grade i ≤ bound i) :
    let S := highLabels e K
    (∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i) ∧ S.card ≤ 12 ∧
      84 + (∑ j ∈ univ \ S, ((S ∩ L.neighbors j).card - 2)) ≤
        5 * (12 - S.card) + ∑ i ∈ S, bound i := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let S := highLabels e K
  let O := univ \ S
  let E := ∑ j ∈ O, ((S ∩ L.neighbors j).card - 2)
  have hSelected : S.map e = K ∩ H := highLabels_map e K
  have hOmitted : O.map e = H \ K := by
    change (univ \ S).map e = H \ K
    rw [Finset.map_sdiff, hSelected]
    ext z
    simp only [mem_sdiff, mem_inter]
    tauto
  have hCount : (K \ H).card + S.card = 12 := by
    rw [show S.card = (K ∩ H).card by rw [← hSelected, card_map],
      card_sdiff_add_card_inter, hSize]
  have hIndependent : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i := by
    intro i hi j hj hEdge
    have hBareEdge := ((h.bare i j).mp hEdge).1
    exact hInd ((mem_highLabels e K i).mp hi) ((mem_highLabels e K j).mp hj)
      hBareEdge.ne hBareEdge
  have hExcess : E ≤ ∑ j ∈ univ \ K, (bareContacts G K j - 2) := by
    calc
      E = ∑ j ∈ H \ K, (bareContacts G (S.map e) j - 2) := by
        rw [← hOmitted, sum_map]
        simp only [E, bareContacts_map_high_labels e L.neighbors h.bare]
      _ ≤ ∑ j ∈ H \ K, (bareContacts G K j - 2) := by
        apply sum_le_sum
        intro j _
        have hPart := bareContacts_partition (G := G) (I := K) (H := H) j
        rw [hSelected]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (sdiff_subset_sdiff_left K (subset_univ H)) (fun _ _ _ => Nat.zero_le _)
  have hFloor := (h.floors K hInd hLocal).2.2.2 hSize
  have hSum := bareDegree_sum_eq_effective_add_excess hInd
  have hSplit := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
  rw [sdiff_inter_self_left, ← hSelected, sum_map] at hSplit
  have hLowSum : (∑ j ∈ K \ H, bareDegree G j) ≤ 5 * (K \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := K \ H) (fun j hj => h.lowDegree j (mem_sdiff.mp hj).2)
  have hHighSum : (∑ i ∈ S, bareDegree G (e i)) ≤ ∑ i ∈ S, bound i := by
    apply sum_le_sum
    intro i _
    exact (h.labelGrade i).le.trans (hBound i)
  change (∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i) ∧ S.card ≤ 12 ∧
    84 + E ≤ 5 * (12 - S.card) + ∑ i ∈ S, bound i
  exact ⟨hIndependent, by omega, by omega⟩

end Erdos151.Order67
