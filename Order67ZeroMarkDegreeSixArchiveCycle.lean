import Order67DegreeSixArchiveArgument

/-! Direct ambient exclusion of degree-six archive case `d086dd72`. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The cycle in this label contains one six-spoke grade-eight high. -/
def zeroMarkH6ArchiveCycle : DegreeSixLabel where
  mask x := #[8256, 8256, 8320, 8320, 8448, 8448, 3, 12, 48, 3072, 4608, 4608, 3072, 63][x.val]?.getD 0
  spokes x := if x = 13 then 4 else if x = 9 then 6 else 7

private def cycleS : Finset (Fin 14) := {6, 7, 8, 9, 12, 13}
private def cycleT : Finset (Fin 14) := {0, 1, 2, 3, 4, 5, 10, 11}
private def cycleAlt6 : Finset (Fin 14) := {0, 1, 7, 8, 10, 11}
private def cycleAlt7 : Finset (Fin 14) := {2, 3, 6, 8, 10, 11}
private def cyclePartners : Finset (Fin 14) := {0, 1, 2, 3, 4, 5}

private theorem cycleCaps : ∀ i, zeroMarkH6ArchiveCycle.grade i ≤ 10 ∧
    zeroMarkH6ArchiveCycle.spokes i ≤ 8 ∧
    zeroMarkH6ArchiveCycle.grade i ≤ 8 + (8 - zeroMarkH6ArchiveCycle.spokes i) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem cycleSource6 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveCycle 6 m S) :
    (m = 3 ∧ S = cycleT) ∨ (m = 2 ∧ S = cycleAlt6) :=
  degreeSixMenuCheck_sound (accept := fun m S => (m = 3 ∧ S = cycleT) ∨ (m = 2 ∧ S = cycleAlt6))
    (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem cycleSource7 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveCycle 7 m S) :
    (m = 3 ∧ S = cycleT) ∨ (m = 2 ∧ S = cycleAlt7) :=
  degreeSixMenuCheck_sound (accept := fun m S => (m = 3 ∧ S = cycleT) ∨ (m = 2 ∧ S = cycleAlt7))
    (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem cycleSource10 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveCycle 10 m S) : m = 2 ∧ S = cycleS :=
  rowCheck_sound (by decide +kernel) h

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem cycleCommon (h : DegreeSixAmbient G e zeroMarkH6ArchiveCycle)
    (i : Fin 14) (hi : i ∈ cyclePartners) : ∃ l ∉ univ.map e, Bare G (e 10) l ∧ Bare G (e i) l := by
  have hData : ∀ j ∈ cyclePartners, zeroMarkH6ArchiveCycle.grade j = 9 ∧
      (zeroMarkH6ArchiveCycle.neighbors j).card ≤ 2 ∧
      j ∉ zeroMarkH6ArchiveCycle.neighbors 10 ∧
      Disjoint (zeroMarkH6ArchiveCycle.neighbors j) (zeroMarkH6ArchiveCycle.neighbors 10) := by
    decide +kernel
  obtain ⟨hNine, hWidth, hMiss, hDisjoint⟩ := hData i hi
  exact h.compulsory_seven_spoke_common_low cycleCaps 10 i (by decide) (by decide) hNine hWidth hMiss hDisjoint

/-- The alternative source-six XI misses too few entrants of either
source-seven terminal. The remaining source-six XII forces six shared
lows at the source-ten XI, with only two discard slots. -/
theorem zero_mark_h6_archive_cycle_excluded (h : DegreeSixAmbient G e zeroMarkH6ArchiveCycle) : False := by
  have hSpokes (i : Fin 14) := (cycleCaps i).2.1
  obtain ⟨R, mR, hIndR, hLocalR, hChainR, hRowR⟩ := degreeSix_exists_terminal h 6 (by decide) (by decide) hSpokes
  rcases cycleSource6 hRowR with ⟨rfl, hT⟩ | ⟨rfl, hAlt⟩
  · have hZero := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndR hLocalR hChainR hT (by decide)
    obtain ⟨K, mK, hInd, hLocal, hChain, hRowK⟩ := degreeSix_exists_terminal h 10 (by decide) (by decide) hSpokes
    obtain ⟨rfl, hS⟩ := cycleSource10 hRowK
    have hBound := degreeSix_compulsory_partner_budget h (A := cyclePartners) (b := 0) (by decide)
      hInd hLocal hChain hS hIndR hT hZero (by decide) (by decide) (by decide)
      (cycleCommon h) (by decide) (by decide)
    have hCard : cyclePartners.card = 6 := by decide
    omega
  · have hZero := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndR hLocalR hChainR hAlt (by decide)
    obtain ⟨K, mK, _, _, hChainK, hRowK⟩ := degreeSix_exists_terminal h 7 (by decide) (by decide) hSpokes
    rcases cycleSource7 hRowK with ⟨rfl, hTK⟩ | ⟨rfl, hAK⟩
    · have hCount := degreeSix_zero_receiver_requires_missed_entrants h cycleCaps hIndR hChainK hTK hAlt
        (by decide) (by decide) (by decide) (by decide) hZero
      have hCard : ((cycleT \ zeroMarkH6ArchiveCycle.neighbors 7) \ cycleAlt6).card = 2 := by decide
      omega
    · exact degreeSix_zero_receiver_blocks_saturated_terminal h cycleCaps (y := 6) hIndR hChainK hAK hAlt
        (by decide) (by decide) (by decide) (by decide) hZero

end Erdos151.Order67
