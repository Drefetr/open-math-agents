import Order67ZeroMarkDegreeSixArchiveAllCycleRows
import Order67ZeroMarkH6CycleThin

/-! A full XII row follows from the two path-center terminal menus. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem allCycleNine (i : Fin 3) :
    zeroMarkH6ArchiveAllCycle.grade (allCyclePath i) = 9 ∧
      (zeroMarkH6ArchiveAllCycle.neighbors (allCyclePath i)).card = 2 := by
  fin_cases i <;> decide +kernel

private theorem allCycleFullSlack (i : Fin 3) (s : Bool) :
    degreeSixSlack zeroMarkH6ArchiveAllCycle (allCyclePath i) 3 (allCycleT s) = 0 := by
  fin_cases i <;> cases s <;> decide +kernel

private theorem allCycleThinWidth (i : Fin 3) (s : Bool) :
    (allCycleThin i s).card = 6 ∧
      (∑ z ∈ allCycleThin i s, zeroMarkH6ArchiveAllCycle.grade z) = 54 := by
  fin_cases i <;> cases s <;> decide +kernel

private theorem allCycleThinZero {K : Finset (Fin n)} (h : DegreeSixAmbient G e zeroMarkH6ArchiveAllCycle)
    (i : Fin 3) (s : Bool) (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e (allCyclePath i))) K 2)
    (hS : highLabels e K = allCycleThin i s) :
    e (allCyclePath i) ∉ K ∧
      (∀ y ∉ K, y ≠ e (allCyclePath i) → bareContacts G K y ≤ 2) ∧
      (∑ l ∈ (univ \ univ.map e) \ K, (bareContacts G K l - 2)) = 0 := by
  apply degreeSix_exact_terminal h (allCycleNine i).1 hInd hLocal hChain
  · rw [hS]; exact (allCycleThinWidth i s).1
  · rw [hS]; exact (allCycleThinWidth i s).2

private theorem allCycleFullZero {K : Finset (Fin n)} (h : DegreeSixAmbient G e zeroMarkH6ArchiveAllCycle)
    (i : Fin 3) (s : Bool) (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e (allCyclePath i))) K 3)
    (hS : highLabels e K = allCycleT s) :
    (∑ l ∈ (univ \ univ.map e) \ K, (bareContacts G K l - 2)) = 0 :=
  degreeSix_zero_excess_of_slack_zero h (allCycleNine i).1 (by decide) hInd hLocal hChain hS
    (allCycleFullSlack i s)

/-- At least one of the two path-center terminals is a full eight-high XII
row, and its omitted-low excess vanishes. -/
theorem all_cycle_exists_full_zero_receiver
    (h : DegreeSixAmbient G e zeroMarkH6ArchiveAllCycle) :
    ∃ (R : Finset (Fin n)) (s : Bool), G.IsIndepSet R ∧ highLabels e R = allCycleT s ∧
      (∑ l ∈ (univ \ univ.map e) \ R, (bareContacts G R l - 2)) = 0 := by
  classical
  have hSpokes : ∀ i, zeroMarkH6ArchiveAllCycle.spokes i ≤ 8 := fun i => (all_cycle_caps i).2.1
  obtain ⟨K, m, hInd, hLocal, hChain, hCandidate⟩ :=
    degreeSix_exists_terminal h (allCyclePath 0) (allCycleNine 0).1 (allCycleNine 0).2 hSpokes
  obtain ⟨s, hMenu⟩ := all_cycle_path_zero_menu hCandidate
  rcases hMenu with ⟨rfl, hFull⟩ | ⟨rfl, hThin⟩
  · exact ⟨K, s, hInd, hFull, allCycleFullZero h 0 s hInd hLocal hChain hFull⟩
  · obtain ⟨R, k, hIndR, hLocalR, hChainR, hCandidateR⟩ :=
      degreeSix_exists_terminal h (allCyclePath 1) (allCycleNine 1).1 (allCycleNine 1).2 hSpokes
    obtain ⟨t, hMenuR⟩ := all_cycle_path_one_menu hCandidateR
    rcases hMenuR with ⟨rfl, hFull⟩ | ⟨rfl, hThinR⟩
    · exact ⟨R, t, hIndR, hFull, allCycleFullZero h 1 t hIndR hLocalR hChainR hFull⟩
    · have hExact := allCycleThinZero h 0 s hInd hLocal hChain hThin
      have hZeroR := (allCycleThinZero h 1 t hIndR hLocalR hChainR hThinR).2.2
      let b := allCycleCenter (!s)
      let a := allCycleCenter s
      let a' := allCycleTwin s
      have hbNotOld : b ∉ zeroMarkH6ArchiveAllCycle.neighbors (allCyclePath 0) := by
        cases s <;> decide +kernel
      have hbNine : zeroMarkH6ArchiveAllCycle.grade b = 9 := by cases s <;> decide +kernel
      have hbWidth : (zeroMarkH6ArchiveAllCycle.neighbors b).card ≤ 2 := by cases s <;> decide +kernel
      have hIndOld : G.IsIndepSet (bareNeighborhood G (e (allCyclePath 0))) := by
        intro x hx y hy _ hxy
        exact (mem_filter.mp hx).2.2 ⟨y, (mem_filter.mp hy).2.1.symm, hxy.symm⟩
      have hNoAppend := h.noAppendR all_cycle_caps (allCyclePath 0) b
        (allCycleNine 0).1 (by rw [(allCycleNine 0).2]) hbNotOld
      have hPure := h.sevenSpokePure all_cycle_caps b hbNine hbWidth
      have hMissHigh : ∀ z ∈ bareNeighborhood G (e (allCyclePath 0)) ∩ univ.map e,
          ¬ Bare G (e b) z := by
        intro z hz
        obtain ⟨i, _, rfl⟩ := mem_map.mp (mem_inter.mp hz).2
        have hi := (h.old (allCyclePath 0) i).mp (mem_inter.mp hz).1
        intro hBare
        have hb := (h.bare b i).mpr hBare
        have hMiss : ∀ i ∈ zeroMarkH6ArchiveAllCycle.neighbors (allCyclePath 0),
            i ∉ zeroMarkH6ArchiveAllCycle.neighbors b := by cases s <;> decide +kernel
        exact hMiss i hi hb
      obtain ⟨l, hl, hlLow, hbl⟩ :=
        bare_shared_old_low_of_no_append hIndOld hNoAppend hPure hMissHigh
      have hMem (i : Fin 14) (hi : i ∈ allCycleThin 0 s) : e i ∈ K :=
        (mem_highLabels e K i).mp (hThin.symm ▸ hi)
      have hNew (i : Fin 14) (hi : i ∈ allCycleThin 0 s)
          (hiOld : i ∉ zeroMarkH6ArchiveAllCycle.neighbors (allCyclePath 0)) :
          e i ∈ K \ bareNeighborhood G (e (allCyclePath 0)) :=
        mem_sdiff.mpr ⟨hMem i hi, fun he => hiOld ((h.old (allCyclePath 0) i).mp he)⟩
      have haNew : e a ∈ K \ bareNeighborhood G (e (allCyclePath 0)) :=
        hNew a (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
      have ha'New : e a' ∈ K \ bareNeighborhood G (e (allCyclePath 0)) :=
        hNew a' (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)
      have hGain : (K ∩ univ.map e).card =
          (bareNeighborhood G (e (allCyclePath 0)) ∩ univ.map e).card + 4 := by
        rw [← highLabels_map, card_map, hThin, h.oldHigh]
        have hw := (allCycleThinWidth 0 s).1
        rw [(allCycleNine 0).2]
        omega
      have hNewSubset : K \ bareNeighborhood G (e (allCyclePath 0)) ⊆
          ({e a, e a', e 7, e 8} : Finset (Fin n)) := by
        have hg := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).2.2
        intro z hz
        obtain ⟨i, _, rfl⟩ := mem_map.mp (hg hz)
        have hi := hThin ▸ (mem_highLabels e K i).mpr (mem_sdiff.mp hz).1
        have hiOld : i ∉ zeroMarkH6ArchiveAllCycle.neighbors (allCyclePath 0) :=
          fun hi => (mem_sdiff.mp hz).2 ((h.old (allCyclePath 0) i).mpr hi)
        have hLabels : (allCycleThin 0 s \ zeroMarkH6ArchiveAllCycle.neighbors (allCyclePath 0)) ⊆
            ({a, a', 7, 8} : Finset (Fin 14)) := by cases s <;> decide +kernel
        have hm := hLabels (mem_sdiff.mpr ⟨hi, hiOld⟩)
        simp only [mem_insert, mem_singleton] at hm ⊢
        rcases hm with rfl | rfl | rfl | rfl <;> simp
      have haGood := h.nineLowGood all_cycle_caps a (by cases s <;> decide +kernel)
        (by cases s <;> decide +kernel)
      have ha'Good := h.nineLowGood all_cycle_caps a' (by cases s <;> decide +kernel)
        (by cases s <;> decide +kernel)
      have hrGood := h.nineLowGood all_cycle_caps 8 (by decide +kernel) (by decide +kernel)
      have hba : Bare G (e b) (e a) := (h.bare b a).mp (by cases s <;> decide +kernel)
      have hba' : Bare G (e b) (e a') := (h.bare b a').mp (by cases s <;> decide +kernel)
      have hbOut : e b ∉ K := fun hb => by
        have hbS := hThin ▸ (mem_highLabels e K b).mpr hb
        have : b ∉ allCycleThin 0 s := by cases s <;> decide +kernel
        exact this hbS
      have hbNe : e b ≠ e (allCyclePath 0) := by
        intro he
        have hEq := e.injective he
        cases s <;> simp [b, allCycleCenter, allCyclePath] at hEq
      have hCap := hExact.2.1 (e b) hbOut hbNe
      have haa' : e a ≠ e a' := fun he => by
        have := e.injective he; cases s <;> simp [a, a', allCycleCenter, allCycleTwin] at this
      have hqr : e (7 : Fin 14) ≠ e 8 := fun he => by have := e.injective he; exact (by decide : (7 : Fin 14) ≠ 8) this
      have hOld : ∀ z ∈ bareNeighborhood G (e (allCyclePath 0)), Bare G (e (allCyclePath 0)) z :=
        fun z hz => (mem_filter.mp hz).2
      obtain ⟨_, hpl, hrl, z, hz, hzLow, hpz, haz, ha'z⟩ :=
        h6_cycle_thin_discarded_lows hChain hGain hOld hl hlLow hbl haNew ha'New haa'
          hba hba' hCap hNewSubset hqr haGood ha'Good hrGood
      by_cases hst : s = t
      · subst t
        have hpR : e (allCyclePath 0) ∈ R := (mem_highLabels e R _).mp (hThinR.symm ▸ (by cases s <;> decide +kernel))
        have haR : e a ∈ R := (mem_highLabels e R _).mp (hThinR.symm ▸ (by cases s <;> decide +kernel))
        have ha'R : e a' ∈ R := (mem_highLabels e R _).mp (hThinR.symm ▸ (by cases s <;> decide +kernel))
        have hx := h6_cycle_thin_cycle_receiver_excess hChain hGain hOld hl hbl haNew ha'New haa'
          hba hba' hCap haGood ha'Good hExact.1 hIndR hpR haR ha'R
        omega
      · have hpR : e (allCyclePath 0) ∈ R := (mem_highLabels e R _).mp (hThinR.symm ▸ (by cases t <;> decide +kernel))
        have hrR : e (8 : Fin 14) ∈ R := (mem_highLabels e R _).mp (hThinR.symm ▸ (by cases t <;> decide +kernel))
        have hbR : e b ∈ R := (mem_highLabels e R _).mp (hThinR.symm ▸ (by cases s <;> cases t <;> simp_all [b, allCycleCenter, allCycleThin, allCyclePath, allCycleSide, DegreeSixLabel.neighbors, zeroMarkH6ArchiveAllCycle] ))
        have hpr : e (allCyclePath 0) ≠ e (8 : Fin 14) := fun he => by have := e.injective he; exact (by decide : allCyclePath 0 ≠ 8) this
        have hrb : e (8 : Fin 14) ≠ e b := fun he => by have := e.injective he; cases s <;> simp [b, allCycleCenter] at this
        have hx := h6_cycle_thin_opposite_receiver_excess hlLow hpl hbl hrl hpr hbNe.symm hrb hIndR hpR hrR hbR
        omega

end Erdos151.Order67
