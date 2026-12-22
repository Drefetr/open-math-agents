import Order67ZeroMarkDegreeFiveArchiveRows
import Order67DiscardedLowPairs

/-! Actual low goodness and compulsory pairs for the first archived label. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

theorem zero_mark_h5_archive_caps : ∀ i : Fin 14,
    zeroMarkH5ArchiveLabel.grade i ≤ 10 ∧ zeroMarkH5ArchiveLabel.spokes i ≤ 8 ∧
      zeroMarkH5ArchiveLabel.grade i ≤ 8 + (8 - zeroMarkH5ArchiveLabel.spokes i) := by
  decide +kernel

/-- All fourteen types in this fixed label are low-good. -/
theorem zero_mark_h5_archive_low_good (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel)
    (z : Fin n) (hz : z ∈ univ.map e) (y : Fin n) (hy : y ∉ univ.map e)
    (hAdj : G.Adj z y) : Bare G z y := by
  classical
  obtain ⟨i, _, rfl⟩ := mem_map.mp hz
  by_cases hi : i = 13
  · subst i
    let H := (univ : Finset (Fin 14)).map e
    let I := bareNeighborhood G (e 13)
    have hCaps (v : Fin n) (hv : v ∈ H) : bareDegree G v ≤ 10 ∧
        bareContacts G (univ \ H) v ≤ 8 ∧
        bareDegree G v ≤ 8 + (8 - bareContacts G (univ \ H) v) := by
      obtain ⟨j, _, rfl⟩ := mem_map.mp hv
      change bareDegree G (e j) ≤ 10 ∧ bareContacts G (univ \ univ.map e) (e j) ≤ 8 ∧
        bareDegree G (e j) ≤ 8 + (8 - bareContacts G (univ \ univ.map e) (e j))
      rw [h.labelGrade, h.spokes]
      exact zero_mark_h5_archive_caps j
    have hSize : I.card = 10 := (h.labelGrade 13).trans (by decide)
    have hWidth : (I ∩ H).card ≤ 5 := (h.oldHigh 13).trans_le (by decide)
    exact isolated_large_high_low_good (by simp) (mem_map.mpr ⟨13, mem_univ _, rfl⟩)
      (Or.inr ⟨hSize, hWidth⟩) (fun v => by simp [I, bareNeighborhood])
      (fun v hv => (hCaps v hv).1) h.lowDegree (fun v hv => (hCaps v hv).2.1)
      (fun v hv => (hCaps v hv).2.2) h.maxIndependent (fun K hInd hK => (h.floors K hInd hK).2) y hy hAdj
  · have hType : ∀ j : Fin 14, j ≠ 13 →
        zeroMarkH5ArchiveLabel.grade j = 9 ∧ (zeroMarkH5ArchiveLabel.neighbors j).card ≤ 3 := by
      decide +kernel
    obtain ⟨hNine, hWidth⟩ := hType i hi
    exact h.nineLowGood zero_mark_h5_archive_caps i hNine hWidth y hy hAdj

/-- A grade-nine width-two center requires a common bare low with a pure
grade-nine partner at high distance at least three. -/
theorem DegreeSixAmbient.compulsory_seven_spoke_common_low {L : DegreeSixLabel}
    (h : DegreeSixAmbient G e L)
    (hCaps : ∀ i, L.grade i ≤ 10 ∧ L.spokes i ≤ 8 ∧ L.grade i ≤ 8 + (8 - L.spokes i))
    (x a : Fin 14) (hxNine : L.grade x = 9) (hxWidth : (L.neighbors x).card ≤ 2)
    (haNine : L.grade a = 9) (haWidth : (L.neighbors a).card ≤ 2)
    (hNotAdj : a ∉ L.neighbors x) (hDisjoint : Disjoint (L.neighbors a) (L.neighbors x)) :
    ∃ l ∉ univ.map e, Bare G (e x) l ∧ Bare G (e a) l := by
  classical
  let H := (univ : Finset (Fin 14)).map e
  let I := bareNeighborhood G (e x)
  have hOld (v : Fin n) : v ∈ I ↔ Bare G (e x) v := by simp [I, bareNeighborhood]
  have hInd : G.IsIndepSet I := by
    intro u hu v hv _ huv
    exact ((hOld u).mp hu).2 ⟨v, ((hOld v).mp hv).1.symm, huv.symm⟩
  have hNoAppend := h.noAppendR hCaps x a hxNine hxWidth hNotAdj
  have hPure := h.sevenSpokePure hCaps a haNine haWidth
  have hMiss (v : Fin n) (hv : v ∈ I ∩ H) : ¬ Bare G (e a) v := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp (mem_inter.mp hv).2
    intro hEdge
    exact Finset.disjoint_left.mp hDisjoint ((h.bare a i).mpr hEdge)
      ((h.old x i).mp (mem_inter.mp hv).1)
  obtain ⟨l, hl, hlLow, hEdge⟩ := bare_shared_old_low_of_no_append hInd hNoAppend hPure hMiss
  exact ⟨l, hlLow, (hOld l).mp hl, hEdge⟩

/-- Every partner at 0, 1, 2, or 4 shares a bare low with source 10. -/
theorem zero_mark_h5_archive_compulsory_low
    (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel)
    (a : Fin 14) (ha : a ∈ ({0, 1, 2, 4} : Finset (Fin 14))) :
    ∃ l ∉ univ.map e, Bare G (e 10) l ∧ Bare G (e a) l := by
  have hData : ∀ i ∈ ({0, 1, 2, 4} : Finset (Fin 14)),
      zeroMarkH5ArchiveLabel.grade i = 9 ∧ (zeroMarkH5ArchiveLabel.neighbors i).card ≤ 2 ∧
      i ∉ zeroMarkH5ArchiveLabel.neighbors 10 ∧
      Disjoint (zeroMarkH5ArchiveLabel.neighbors i) (zeroMarkH5ArchiveLabel.neighbors 10) := by
    decide +kernel
  obtain ⟨hNine, hWidth, hNotAdj, hDisjoint⟩ := hData a ha
  exact h.compulsory_seven_spoke_common_low zero_mark_h5_archive_caps 10 a
    (by decide) (by decide) hNine hWidth hNotAdj hDisjoint

end Erdos151.Order67
