import Order67DegreeSixArchiveArgument

/-! Direct ambient exclusion of degree-six archive case `b543f25e`. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def zeroMarkH6ArchiveMiddle : DegreeSixLabel where
  mask x := #[8256, 8256, 8320, 8448, 8704, 9216, 3, 2052, 2056, 4112, 4128, 384, 1536, 63][x.val]?.getD 0
  spokes x := if x = 13 then 4 else 7

private def middleS : Finset (Fin 14) := {6, 7, 8, 9, 10, 13}
private def middleT : Finset (Fin 14) := {0, 1, 2, 3, 4, 5, 11, 12}
private def middleAlt0 : Finset (Fin 14) := {0, 1, 7, 8, 9, 10}
private def middleAlt4 : Finset (Fin 14) := {4, 5, 6, 7, 8, 12}
private def middlePartners : Finset (Fin 14) := {0, 1, 4, 5, 12}

private theorem middleCaps : ∀ i, zeroMarkH6ArchiveMiddle.grade i ≤ 10 ∧
    zeroMarkH6ArchiveMiddle.spokes i ≤ 8 ∧
    zeroMarkH6ArchiveMiddle.grade i ≤ 8 + (8 - zeroMarkH6ArchiveMiddle.spokes i) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem middleSource0 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveMiddle 0 m S) : m = 2 ∧ S = middleS :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem middleSource4 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveMiddle 4 m S) : m = 2 ∧ S = middleS :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem middleSource6 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveMiddle 6 m S) :
    (m = 3 ∧ S = middleT) ∨ (m = 2 ∧ S = middleAlt0) :=
  degreeSixMenuCheck_sound (accept := fun m S => (m = 3 ∧ S = middleT) ∨ (m = 2 ∧ S = middleAlt0))
    (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem middleSource11 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH6ArchiveMiddle 11 m S) :
    m = 2 ∧ (S = middleS ∨ S = middleAlt0 ∨ S = middleAlt4) :=
  degreeSixMenuCheck_sound (accept := fun m S => m = 2 ∧ (S = middleS ∨ S = middleAlt0 ∨ S = middleAlt4))
    (by decide +kernel) h

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem middleCommon (h : DegreeSixAmbient G e zeroMarkH6ArchiveMiddle)
    (i : Fin 14) (hi : i ∈ middlePartners) : ∃ l ∉ univ.map e, Bare G (e 11) l ∧ Bare G (e i) l := by
  have hData : ∀ j ∈ middlePartners, zeroMarkH6ArchiveMiddle.grade j = 9 ∧
      (zeroMarkH6ArchiveMiddle.neighbors j).card ≤ 2 ∧
      j ∉ zeroMarkH6ArchiveMiddle.neighbors 11 ∧
      Disjoint (zeroMarkH6ArchiveMiddle.neighbors j) (zeroMarkH6ArchiveMiddle.neighbors 11) := by
    decide +kernel
  obtain ⟨hNine, hWidth, hMiss, hDisjoint⟩ := hData i hi
  exact h.compulsory_seven_spoke_common_low middleCaps 11 i (by decide) (by decide) hNine hWidth hMiss hDisjoint

/-- Saturated pairs remove the alternative XI supports. The surviving
terminals then require five shared lows at source eleven within budget three. -/
theorem zero_mark_h6_archive_middle_excluded (h : DegreeSixAmbient G e zeroMarkH6ArchiveMiddle) : False := by
  have hSpokes (i : Fin 14) := (middleCaps i).2.1
  obtain ⟨J, mJ, _, _, hChainJ, hRowJ⟩ := degreeSix_exists_terminal h 0 (by decide) (by decide) hSpokes
  obtain ⟨rfl, hJ⟩ := middleSource0 hRowJ
  have hAlt0 (R : Finset (Fin n)) (x : Fin 14) (hx : zeroMarkH6ArchiveMiddle.grade x = 9)
      (hIndR : G.IsIndepSet R) (hLocalR : OrdinaryLocal G R)
      (hChainR : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) R 2)
      (hR : highLabels e R = middleAlt0) (hSlack : degreeSixSlack zeroMarkH6ArchiveMiddle x 2 middleAlt0 = 0) : False := by
    have hZero := degreeSix_zero_excess_of_slack_zero h hx (by decide) hIndR hLocalR hChainR hR hSlack
    exact degreeSix_zero_receiver_blocks_saturated_terminal h middleCaps (y := 0) hIndR hChainJ hJ hR
      (by decide) (by decide) (by decide) (by decide) hZero
  obtain ⟨R, mR, hIndR, hLocalR, hChainR, hRowR⟩ := degreeSix_exists_terminal h 6 (by decide) (by decide) hSpokes
  rcases middleSource6 hRowR with ⟨rfl, hT⟩ | ⟨rfl, hRAlt⟩
  · have hZero := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndR hLocalR hChainR hT (by decide)
    obtain ⟨K, mK, hInd, hLocal, hChain, hRowK⟩ := degreeSix_exists_terminal h 11 (by decide) (by decide) hSpokes
    obtain ⟨rfl, hS | hKAlt0 | hKAlt4⟩ := middleSource11 hRowK
    · have hBound := degreeSix_compulsory_partner_budget h (A := middlePartners) (b := 1) (by decide)
        hInd hLocal hChain hS hIndR hT hZero (by decide) (by decide) (by decide)
        (middleCommon h) (by decide) (by decide)
      have hCard : middlePartners.card = 5 := by decide
      omega
    · exact hAlt0 K 11 (by decide) hInd hLocal hChain hKAlt0 (by decide)
    · obtain ⟨J4, mJ4, _, _, hChainJ4, hRowJ4⟩ := degreeSix_exists_terminal h 4 (by decide) (by decide) hSpokes
      obtain ⟨rfl, hJ4⟩ := middleSource4 hRowJ4
      have hZeroK := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hInd hLocal hChain hKAlt4 (by decide)
      exact degreeSix_zero_receiver_blocks_saturated_terminal h middleCaps (y := 10) hInd hChainJ4 hJ4 hKAlt4
        (by decide) (by decide) (by decide) (by decide) hZeroK
  · exact hAlt0 R 6 (by decide) hIndR hLocalR hChainR hRAlt (by decide)

end Erdos151.Order67
