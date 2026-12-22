import Order67ZeroMarkDegreeFiveRows
import Order67IsolatedSpokePurity

/-! A compulsory shared low for the fixed zero-mark degree-five label. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

open Classical in
/-- Labels 0 and 7 have a common bare low. Their bare neighborhoods have
size nine and high width two. The fixed high graph has neither a 0--7 edge
nor a common high neighbor, so the no-append theorem forces the contact to
occur at a low. -/
theorem zero_mark_h5_common_low_zero_seven
    {e : Fin 14 ↪ Fin n} (h : ZeroMarkH5Ambient G e) :
    ∃ a : Fin n, a ∉ (univ : Finset (Fin 14)).map e ∧
      Bare G (e 0) a ∧ Bare G (e 7) a := by
  let H := (univ : Finset (Fin 14)).map e
  let I (i : Fin 14) := bareNeighborhood G (e i)
  have hH : H.card = 14 := by simp [H]
  have hMember (i : Fin 14) : e i ∈ H := mem_map.mpr ⟨i, mem_univ i, rfl⟩
  have hHigh : ∀ z ∈ H, bareDegree G z ≤ 10 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    rw [h.grade i]
    fin_cases i <;> decide
  have hLow : ∀ z ∉ H, bareDegree G z ≤ 5 := by
    intro z hz
    exact h.lowDegree z hz
  have hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    rw [h.spokes i]
    fin_cases i <;> decide
  have hDeficit : ∀ z ∈ H,
      bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z) := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    rw [h.grade i, h.spokes i]
    fin_cases i <;> decide
  have hFloor : ∀ S : Finset (Fin n), OrdinaryLocal G S →
      let effective := ∑ z ∈ univ \ S, min (bareContacts G S z) 2
      (S.card = 10 → 63 ≤ effective) ∧ (S.card = 11 → 74 ≤ effective) ∧
        (S.card = 12 → 84 ≤ effective) := by
    intro S hLocal
    have hf := h.floors S hLocal
    exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2⟩
  have hMapped (i : Fin 14) : (zeroMarkH5Label.neighbors i).map e = I i ∩ H := by
    rw [← highLabels_map]
    congr 1
    ext j
    simpa only [mem_highLabels] using (h.bare i j).trans ((h.old i (e j)).symm)
  have hSize0 : (I 0).card = 9 := (h.grade 0).trans (by decide)
  have hWidth0 : (I 0 ∩ H).card ≤ 2 := by
    rw [← hMapped 0, card_map]
    decide
  have hSize7 : (I 7).card = 9 := (h.grade 7).trans (by decide)
  have hWidth7 : (I 7 ∩ H).card ≤ 2 := by
    rw [← hMapped 7, card_map]
    decide
  have hInd0 : G.IsIndepSet (I 0) := by
    intro u hu v hv _ huv
    exact ((h.old 0 u).mp hu).2 ⟨v, ((h.old 0 v).mp hv).1.symm, huv.symm⟩
  have hPure7 : ∀ z, G.Adj (e 7) z → Bare G (e 7) z :=
    isolated_spoke_center_pure hH (hMember 7) (Or.inl ⟨hSize7, hWidth7⟩)
      (h.old 7) hHigh hLow hSpokes hDeficit h.maxIndependent (fun K _ hLocal => hFloor K hLocal)
  have h7Out : e 7 ∉ I 0 := by
    intro he
    have hb := (h.old 0 (e 7)).mp he
    have hn := (h.bare 0 7).mpr hb
    have hNo : (7 : Fin 14) ∉ zeroMarkH5Label.neighbors 0 := by decide
    exact hNo hn
  have hNoAppend : ¬ G.IsIndepSet (insert (e 7) (I 0) : Finset (Fin n)) :=
    isolated_spoke_center_no_append hH (hMember 0) h7Out
      (Or.inl ⟨hSize0, hWidth0⟩) (fun z hz => (h.old 0 z).mp hz)
      hHigh hLow hSpokes hDeficit h.maxIndependent (fun K _ hLocal => hFloor K hLocal)
  have hNoCommon : zeroMarkH5Label.neighbors 0 ∩ zeroMarkH5Label.neighbors 7 = ∅ := by decide
  have hMissHigh : ∀ z ∈ I 0 ∩ H, ¬ Bare G (e 7) z := by
    intro z hz hb
    obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hzH
    have h0i := (h.bare 0 i).mpr ((h.old 0 (e i)).mp hzI)
    have h7i := (h.bare 7 i).mpr hb
    have hi : i ∈ zeroMarkH5Label.neighbors 0 ∩ zeroMarkH5Label.neighbors 7 :=
      mem_inter.mpr ⟨h0i, h7i⟩
    rw [hNoCommon] at hi
    simp at hi
  obtain ⟨a, haI, haLow, h7a⟩ :=
    bare_shared_old_low_of_no_append hInd0 hNoAppend hPure7 hMissHigh
  exact ⟨a, haLow, (h.old 0 a).mp haI, h7a⟩

end Erdos151.Order67
