import Order67ZeroMarkDegreeSixArchiveAllCycleThinCover
import Order67ZeroMarkH6CycleFull

/-! A full path terminal excludes the all-grade-nine cycle label. -/
namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private def allCycleOldSlot (p : Fin 3) (j : Fin 2) : Fin 14 := ⟨2 * p.val + j.val, by omega⟩

private theorem all_cycle_center_rank (s : Bool) :
    zeroMarkH6ArchiveAllCycle.grade (allCycleCenter s) = 9 ∧
      (zeroMarkH6ArchiveAllCycle.neighbors (allCycleCenter s)).card = 2 := by
  cases s <;> decide

private theorem all_cycle_center_old_partner (h : DegreeSixAmbient G e zeroMarkH6ArchiveAllCycle)
    (s : Bool) (i : Fin 14) (hi : i ∈ allCycleOld) :
    ∃ l ∉ univ.map e, Bare G (e (allCycleCenter s)) l ∧ Bare G (e i) l := by
  have hData : ∀ (s : Bool), ∀ i ∈ allCycleOld, zeroMarkH6ArchiveAllCycle.grade i = 9 ∧
      (zeroMarkH6ArchiveAllCycle.neighbors i).card ≤ 2 ∧
      i ∉ zeroMarkH6ArchiveAllCycle.neighbors (allCycleCenter s) ∧
      Disjoint (zeroMarkH6ArchiveAllCycle.neighbors i) (zeroMarkH6ArchiveAllCycle.neighbors (allCycleCenter s)) := by
    decide +kernel
  obtain ⟨hNine, hWidth, hMiss, hDisjoint⟩ := hData s i hi
  exact h.compulsory_seven_spoke_common_low all_cycle_caps (allCycleCenter s) i
    (all_cycle_center_rank s).1 (all_cycle_center_rank s).2.le hNine hWidth hMiss hDisjoint

private theorem all_cycle_center_thin_impossible
    (h : DegreeSixAmbient G e zeroMarkH6ArchiveAllCycle) {s : Bool} {p : Fin 3} {K R : Finset (Fin n)}
    (hIndK : G.IsIndepSet K) (hLocalK : OrdinaryLocal G K)
    (hChainK : OrdinaryEnlargementChain G (bareNeighborhood G (e (allCycleCenter s))) K 2)
    (hThin : highLabels e K = allCycleThin p (!s))
    (hIndR : G.IsIndepSet R) (hFull : highLabels e R = allCycleT s)
    (hZeroR : (∑ l ∈ (univ \ univ.map e) \ R, (bareContacts G R l - 2)) = 0) : False := by
  classical
  let L := zeroMarkH6ArchiveAllCycle
  let x := allCycleCenter s
  let u := allCyclePath p
  let S := allCycleThin p (!s)
  let H := (univ : Finset (Fin 14)).map e
  let I := bareNeighborhood G (e x)
  let U := ((H \ K).erase (e x)).filter fun z => 2 ≤ bareContacts G (K ∩ H) z
  have hThinFacts : ∀ (s : Bool) (p : Fin 3),
      let S := allCycleThin p (!s)
      let x := allCycleCenter s
      let u := allCyclePath p
      S.card = 6 ∧ x ∉ S ∧ x ∈ allCycleT s ∧ degreeSixSlack L x 2 S = 0 ∧
        u ∉ S ∧ u ≠ x ∧ 2 ≤ L.crossings u S ∧ L.grade u = 9 ∧ (L.neighbors u).card ≤ 2 ∧
        u ∉ L.neighbors x ∧ Disjoint (L.neighbors u) (L.neighbors x) := by decide +kernel
  obtain ⟨hWidth, hxS, hxR, hSlack, huS, hux, hCross, huNine, huWidth, huNot, hDisjoint⟩ := hThinFacts s p
  have hTwinFacts : ∀ (s : Bool) (p : Fin 3) (j : Fin 2),
      let v := allCycleOldSlot p j
      v ∈ allCycleThin p (!s) ∧ v ∉ L.neighbors (allCycleCenter s) ∧
        v ∈ allCycleT s ∧ v ∈ L.neighbors (allCyclePath p) := by decide +kernel
  have hTwinsDifferent : ∀ p, allCycleOldSlot p 0 ≠ allCycleOldSlot p 1 := by decide
  have hGrade : ∀ (s : Bool) (p : Fin 3), ∀ v ∈ allCycleThin p (!s),
      L.grade v = 9 ∧ (L.neighbors v).card ≤ 3 := by decide +kernel
  have hGain : (K ∩ H).card = (I ∩ H).card + 4 := by
    rw [← highLabels_map, card_map, hThin, hWidth, h.oldHigh, (all_cycle_center_rank s).2]
  have hNew := (enlargement_chain_of_full_high_gain hChainK.toEnlargementChain hGain).2.2
  have hInK (v : Fin 14) (hv : v ∈ S) : e v ∈ K := (mem_highLabels e K v).mp (hThin.symm ▸ hv)
  have hInR (v : Fin 14) (hv : v ∈ allCycleT s) : e v ∈ R :=
    (mem_highLabels e R v).mp (hFull.symm ▸ hv)
  have huU : e u ∈ U := by
    have huK : e u ∉ K := fun hz => huS (hThin ▸ (mem_highLabels e K u).mpr hz)
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨fun he => hux (e.injective he),
      mem_sdiff.mpr ⟨mem_map.mpr ⟨u, mem_univ _, rfl⟩, huK⟩⟩, ?_⟩
    rw [← highLabels_map e K, hThin, bareContacts_map_high_labels e L.neighbors h.bare]
    simpa [DegreeSixLabel.crossings, inter_comm] using hCross
  have hGood (z : Fin n) (hz : z ∈ K \ I) (l : Fin n) (hl : l ∉ H) (hAdj : G.Adj z l) :
      Bare G z l := by
    obtain ⟨v, _, rfl⟩ := mem_map.mp (hNew hz)
    obtain ⟨hv9, hvWidth⟩ := hGrade s p v (hThin ▸ (mem_highLabels e K v).mpr (mem_sdiff.mp hz).1)
    exact h.nineLowGood all_cycle_caps v hv9 hvWidth l hl hAdj
  obtain ⟨l, hlH, hxl, hul⟩ := h.compulsory_seven_spoke_common_low all_cycle_caps x u
    (all_cycle_center_rank s).1 (all_cycle_center_rank s).2.le huNine huWidth huNot hDisjoint
  have hDiscard : l ∈ I \ K := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxl⟩, ?_⟩
    intro hlK
    have hCost := degreeSix_terminal_low_charges h (all_cycle_center_rank s).1 (by decide) hIndK hLocalK hChainK
    change (∑ l ∈ (univ \ H) \ K, (bareContacts G K l - 2)) +
      (∑ l ∈ K \ H, bareContacts G U l) ≤ degreeSixSlack L x 2 (highLabels e K) at hCost
    rw [hThin, hSlack] at hCost
    have hlRetained : l ∈ K \ H := mem_sdiff.mpr ⟨hlK, hlH⟩
    have hCharge : bareContacts G U l ≤ ∑ z ∈ K \ H, bareContacts G U z :=
      single_le_sum (f := bareContacts G U) (fun _ _ => Nat.zero_le _) hlRetained
    have hBareRev : Bare G l (e u) := ⟨hul.1.symm, fun ⟨a, h1, h2⟩ => hul.2 ⟨a, h2, h1⟩⟩
    have hPositive : 0 < bareContacts G U l := card_pos.mpr ⟨e u, mem_filter.mpr ⟨huU, hBareRev⟩⟩
    omega
  obtain ⟨hpS, hpNot, hpR, hpU⟩ := hTwinFacts s p 0
  obtain ⟨hqS, hqNot, hqR, hqU⟩ := hTwinFacts s p 1
  have hPNew : e (allCycleOldSlot p 0) ∈ K \ I :=
    mem_sdiff.mpr ⟨hInK _ hpS, fun hz => hpNot ((h.old x _).mp hz)⟩
  have hQNew : e (allCycleOldSlot p 1) ∈ K \ I :=
    mem_sdiff.mpr ⟨hInK _ hqS, fun hz => hqNot ((h.old x _).mp hz)⟩
  exact saturated_two_swap_no_discard_at_common_neighbor hChainK hGain
    (fun a ha => (mem_filter.mp ha).2)
    (mem_inter.mpr ⟨hInR x hxR, mem_map.mpr ⟨x, mem_univ _, rfl⟩⟩)
    (fun hz => hxS (hThin ▸ (mem_highLabels e K x).mpr (mem_sdiff.mp hz).1))
    hPNew hQNew (fun he => hTwinsDifferent p (e.injective he)) (hInR _ hpR) (hInR _ hqR)
    hGood hIndR hZeroR hDiscard hul ((h.bare u _).mp hpU) ((h.bare u _).mp hqU)

/-- A zero-excess full path support excludes all ranks of a cycle center
on its selected side. -/
theorem all_cycle_full_receiver_impossible (h : DegreeSixAmbient G e zeroMarkH6ArchiveAllCycle)
    {s : Bool} {R : Finset (Fin n)} (hIndR : G.IsIndepSet R) (hFull : highLabels e R = allCycleT s)
    (hZeroR : (∑ l ∈ (univ \ univ.map e) \ R, (bareContacts G R l - 2)) = 0) : False := by
  obtain ⟨K, m, hInd, hLocal, hChain, hRow⟩ := degreeSix_exists_terminal h (allCycleCenter s)
    (all_cycle_center_rank s).1 (all_cycle_center_rank s).2 (fun i => (all_cycle_caps i).2.1)
  rcases all_cycle_center_menu s hRow with ⟨rfl, hS⟩ | ⟨rfl, hT⟩ | ⟨p, rfl, hThin⟩
  · have hFacts : ∀ s, allCycleCenter s ∈ allCycleT s ∧ allCycleCenter s ∉ allCycleOld ∧
        allCycleOld ⊆ allCycleT s ∧
        (∀ i ∈ allCycleOld, i ∉ allCycleS (!s) ∧ 2 ≤ zeroMarkH6ArchiveAllCycle.crossings i (allCycleS (!s))) ∧
        degreeSixSlack zeroMarkH6ArchiveAllCycle (allCycleCenter s) 2 (allCycleS (!s)) = 1 := by decide +kernel
    obtain ⟨hxR, hxA, hAT, hSat, hSlack⟩ := hFacts s
    have hBound := degreeSix_compulsory_partner_budget h (A := allCycleOld) (all_cycle_center_rank s).1
      hInd hLocal hChain hS hIndR hFull hZeroR hxR hxA hAT (all_cycle_center_old_partner h s) hSat hSlack
    have hCard : allCycleOld.card = 6 := by decide
    omega
  · have hFacts : ∀ s,
        let x := allCycleCenter s
        let S := allCycleT (!s)
        let T := allCycleT s
        S.card = (zeroMarkH6ArchiveAllCycle.neighbors x).card + 6 ∧ x ∉ S ∧ x ∈ T ∧
        (∀ i ∈ S, i ∉ zeroMarkH6ArchiveAllCycle.neighbors x → zeroMarkH6ArchiveAllCycle.grade i = 9 ∧
          (zeroMarkH6ArchiveAllCycle.neighbors i).card ≤ 3) ∧
        ((S \ zeroMarkH6ArchiveAllCycle.neighbors x) \ T).card = 0 := by
      decide +kernel
    obtain ⟨hWidth, hxS, hxT, hGood, hCard⟩ := hFacts s
    have hCount := degreeSix_zero_receiver_requires_missed_entrants h all_cycle_caps hIndR hChain hT hFull
      hWidth hxS hxT hGood hZeroR
    omega
  · exact all_cycle_center_thin_impossible h hInd hLocal hChain hThin hIndR hFull hZeroR

/-- The two path terminals force a full zero-excess receiver, and that
receiver excludes the remaining all-grade-nine cycle geometry. -/
theorem zero_mark_h6_archive_all_cycle_excluded (h : DegreeSixAmbient G e zeroMarkH6ArchiveAllCycle) : False := by
  obtain ⟨R, s, hInd, hSupport, hZero⟩ := all_cycle_exists_full_zero_receiver h
  exact all_cycle_full_receiver_impossible h hInd hSupport hZero

end Erdos151.Order67
