import Order67ZeroMarkDegreeFiveArchiveRows
import Order67ArchivedFiveSecondSupport

/-! The actual source-five and source-ten terminals in the first archived degree-five case. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- The four new highs in the source-zero XI. -/
def zeroMarkH5ArchiveSource0Entrants : Finset (Fin 14) := {6, 7, 8, 12}

private theorem archiveFullHighGain (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel)
    {x : Fin 14} {K : Finset (Fin n)} {m : Nat}
    (hWidth : (highLabels e K).card = (zeroMarkH5ArchiveLabel.neighbors x).card + 2 * m) :
    (K ∩ univ.map e).card = (bareNeighborhood G (e x) ∩ univ.map e).card + 2 * m := by
  rw [← highLabels_map, card_map, h.oldHigh]
  exact hWidth

/-- Source zero realizes its unique saturated XI with four labeled entrants. -/
theorem zero_mark_h5_archive_source0_chain (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel) :
    ∃ K : Finset (Fin n), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e 0)) K 2 ∧
      highLabels e K = zeroMarkH5ArchiveS ∧
      (K ∩ univ.map e).card = (bareNeighborhood G (e 0) ∩ univ.map e).card + 4 ∧
      K \ bareNeighborhood G (e 0) = zeroMarkH5ArchiveSource0Entrants.map e := by
  obtain ⟨K, m, hInd, hLocal, hChain, hMenu, _, hWidth⟩ :=
    zero_mark_h5_archive_exists_terminal h 0 (Or.inl rfl)
  have hChosen : m = 2 ∧ highLabels e K = zeroMarkH5ArchiveS := by
    simpa [zeroMarkH5ArchiveMenu] using hMenu
  obtain ⟨rfl, hLabels⟩ := hChosen
  let I := bareNeighborhood G (e 0)
  let H := (univ : Finset (Fin 14)).map e
  have hGain : (K ∩ H).card = (I ∩ H).card + 4 := archiveFullHighGain h hWidth
  have hNew := (enlargement_chain_of_full_high_gain hChain.toEnlargementChain hGain).2.2
  have hOldLabels : highLabels e I = zeroMarkH5ArchiveLabel.neighbors 0 := by
    ext i
    exact (mem_highLabels e I i).trans (h.old 0 i)
  have hEntrants : K \ I = (highLabels e K \ highLabels e I).map e := by
    rw [Finset.map_sdiff, highLabels_map, highLabels_map]
    ext z
    simp only [mem_sdiff, mem_inter]
    constructor
    · intro hz
      exact ⟨⟨hz.1, hNew (mem_sdiff.mpr hz)⟩, fun hzIH => hz.2 hzIH.1⟩
    · intro hz
      exact ⟨hz.1.1, fun hzI => hz.2 ⟨hzI, hz.1.2⟩⟩
  rw [hLabels, hOldLabels] at hEntrants
  have hDifference : zeroMarkH5ArchiveS \ zeroMarkH5ArchiveLabel.neighbors 0 =
      zeroMarkH5ArchiveSource0Entrants := by decide
  rw [hDifference] at hEntrants
  exact ⟨K, hInd, hLocal, hChain, hLabels, hGain, hEntrants⟩

/-- A grade-nine XI with support S0 would have zero omitted-low excess,
although it contains source zero and all four entrants of its saturated XI. -/
theorem zero_mark_h5_archive_S0_impossible (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel)
    (hGood : ∀ z ∈ univ.map e, ∀ a ∉ univ.map e, G.Adj z a → Bare G z a)
    {x : Fin 14} {R : Finset (Fin n)} (hNine : zeroMarkH5ArchiveLabel.grade x = 9)
    (hIndR : G.IsIndepSet R) (hLocalR : OrdinaryLocal G R)
    (hChainR : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) R 2)
    (hLabelsR : highLabels e R = zeroMarkH5ArchiveS0) : False := by
  classical
  obtain ⟨_, _, hZero⟩ := degreeSix_exact_terminal h hNine hIndR hLocalR hChainR
    (by rw [hLabelsR]; decide) (by rw [hLabelsR]; exact zero_mark_h5_archive_support_grades.2.1)
  obtain ⟨K, _, _, hChain, hLabels, hGain, hEntrants⟩ := zero_mark_h5_archive_source0_chain h
  let I := bareNeighborhood G (e 0)
  let H := (univ : Finset (Fin 14)).map e
  have hCenterNotNew : e 0 ∉ K \ I := by
    intro hc
    have hMem := (mem_highLabels e K 0).mpr (mem_sdiff.mp hc).1
    rw [hLabels] at hMem
    exact (by decide : (0 : Fin 14) ∉ zeroMarkH5ArchiveS) hMem
  have hNewSelected : K \ I ⊆ R := by
    change K \ I = zeroMarkH5ArchiveSource0Entrants.map e at hEntrants
    rw [hEntrants]
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hz
    apply (mem_highLabels e R i).mp
    rw [hLabelsR]
    exact (by decide : zeroMarkH5ArchiveSource0Entrants ⊆ zeroMarkH5ArchiveS0) hi
  have hCenterSelected : e 0 ∈ R := by
    apply (mem_highLabels e R 0).mp
    rw [hLabelsR]
    decide
  have hNewHigh : K \ I ⊆ H := by
    change K \ I = zeroMarkH5ArchiveSource0Entrants.map e at hEntrants
    rw [hEntrants]
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  exact archived_five_saturated_entrants_in_zero_excess_row_impossible hChain hGain
    (fun _ ha => (mem_filter.mp ha).2) hCenterNotNew hNewSelected hCenterSelected
    (fun z hz => hGood z (hNewHigh hz)) hIndR hZero

/-- Source five uses the saturated XII with support T. -/
theorem zero_mark_h5_archive_source5_terminal (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel)
    (hGood : ∀ z ∈ univ.map e, ∀ a ∉ univ.map e, G.Adj z a → Bare G z a) :
    ∃ K : Finset (Fin n), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e 5)) K 3 ∧
      highLabels e K = zeroMarkH5ArchiveT ∧
      (K ∩ univ.map e).card = (bareNeighborhood G (e 5) ∩ univ.map e).card + 6 := by
  obtain ⟨K, m, hInd, hLocal, hChain, hMenu, _, hWidth⟩ :=
    zero_mark_h5_archive_exists_terminal h 5 (Or.inr (Or.inl rfl))
  have hChoice : (m = 2 ∧ highLabels e K = zeroMarkH5ArchiveS0) ∨
      (m = 3 ∧ highLabels e K = zeroMarkH5ArchiveT) := by
    simpa [zeroMarkH5ArchiveMenu] using hMenu
  rcases hChoice with ⟨rfl, hLabels⟩ | ⟨rfl, hLabels⟩
  · exact (zero_mark_h5_archive_S0_impossible h hGood (by decide) hInd hLocal hChain hLabels).elim
  · exact ⟨K, hInd, hLocal, hChain, hLabels, archiveFullHighGain h hWidth⟩

/-- Source ten uses the saturated XI with support S. -/
theorem zero_mark_h5_archive_source10_terminal (h : DegreeSixAmbient G e zeroMarkH5ArchiveLabel)
    (hGood : ∀ z ∈ univ.map e, ∀ a ∉ univ.map e, G.Adj z a → Bare G z a) :
    ∃ K : Finset (Fin n), G.IsIndepSet K ∧ OrdinaryLocal G K ∧
      OrdinaryEnlargementChain G (bareNeighborhood G (e 10)) K 2 ∧
      highLabels e K = zeroMarkH5ArchiveS ∧
      (K ∩ univ.map e).card = (bareNeighborhood G (e 10) ∩ univ.map e).card + 4 := by
  obtain ⟨K, m, hInd, hLocal, hChain, hMenu, _, hWidth⟩ :=
    zero_mark_h5_archive_exists_terminal h 10 (Or.inr (Or.inr rfl))
  have hChoice : (m = 2 ∧ highLabels e K = zeroMarkH5ArchiveS) ∨
      (m = 2 ∧ highLabels e K = zeroMarkH5ArchiveS0) := by
    simpa [zeroMarkH5ArchiveMenu] using hMenu
  rcases hChoice with ⟨rfl, hLabels⟩ | ⟨rfl, hLabels⟩
  · exact ⟨K, hInd, hLocal, hChain, hLabels, archiveFullHighGain h hWidth⟩
  · exact (zero_mark_h5_archive_S0_impossible h hGood (by decide) hInd hLocal hChain hLabels).elim

end Erdos151.Order67
