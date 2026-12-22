import Order67DegreeSixArchiveArgument

/-! A direct ambient exclusion of archive case `db7d73212`. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The graph and spokes of the second case in the archived numbering. -/
def zeroMarkH5SecondArchive : DegreeSixLabel where
  mask x := #[8224, 8256, 8320, 8448, 12288, 513, 514, 1028, 2056, 96, 4224, 4352, 3088, 31][x.val]?.getD 0
  spokes x := #[7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 6, 5][x.val]?.getD 0

private def secondT : Finset (Fin 14) := {0, 1, 2, 3, 4, 9, 10, 11}
private def secondS : Finset (Fin 14) := {5, 6, 7, 8, 12, 13}
private def secondAlt : Finset (Fin 14) := {0, 1, 7, 8, 9, 12}
private def secondPartners : Finset (Fin 14) := {0, 1, 3, 9}

private theorem secondCaps : ∀ i, zeroMarkH5SecondArchive.grade i ≤ 10 ∧
    zeroMarkH5SecondArchive.spokes i ≤ 8 ∧
    zeroMarkH5SecondArchive.grade i ≤ 8 + (8 - zeroMarkH5SecondArchive.spokes i) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem secondSource0Menu {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH5SecondArchive 0 m S) : m = 2 ∧ S = secondS :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem secondSource5Menu {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH5SecondArchive 5 m S) :
    (m = 3 ∧ S = secondT) ∨ (m = 2 ∧ S = secondAlt) :=
  degreeSixMenuCheck_sound (accept := fun m S => (m = 3 ∧ S = secondT) ∨ (m = 2 ∧ S = secondAlt))
    (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem secondSource10Menu {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH5SecondArchive 10 m S) : m = 2 ∧ (S = secondS ∨ S = secondAlt) :=
  degreeSixMenuCheck_sound (accept := fun m S => m = 2 ∧ (S = secondS ∨ S = secondAlt))
    (by decide +kernel) h

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem secondCommon (h : DegreeSixAmbient G e zeroMarkH5SecondArchive)
    (i : Fin 14) (hi : i ∈ secondPartners) :
    ∃ l ∉ univ.map e, Bare G (e 10) l ∧ Bare G (e i) l := by
  have hData : ∀ j ∈ secondPartners, zeroMarkH5SecondArchive.grade j = 9 ∧
      (zeroMarkH5SecondArchive.neighbors j).card ≤ 2 ∧
      j ∉ zeroMarkH5SecondArchive.neighbors 10 ∧
      Disjoint (zeroMarkH5SecondArchive.neighbors j) (zeroMarkH5SecondArchive.neighbors 10) := by
    decide +kernel
  obtain ⟨hNine, hWidth, hMiss, hDisjoint⟩ := hData i hi
  exact h.compulsory_seven_spoke_common_low secondCaps 10 i (by decide) (by decide) hNine hWidth hMiss hDisjoint

private theorem secondAlt_impossible (h : DegreeSixAmbient G e zeroMarkH5SecondArchive)
    {K R : Finset (Fin n)} (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e 0)) K 2)
    (hS : highLabels e K = secondS) (hIndR : G.IsIndepSet R) (hR : highLabels e R = secondAlt)
    (hZero : (∑ l ∈ (univ \ univ.map e) \ R, (bareContacts G R l - 2)) = 0) : False :=
  degreeSix_zero_receiver_blocks_saturated_terminal h secondCaps (y := 6) hIndR hChain hS hR
    (by decide) (by decide) (by decide) (by decide) hZero

/-- The source-0 pairing excludes the alternative support. The two
remaining terminals require four distinct shared lows with only three available slots. -/
theorem zero_mark_h5_second_archive_excluded (h : DegreeSixAmbient G e zeroMarkH5SecondArchive) : False := by
  obtain ⟨J, mJ, _, _, hChainJ, hRowJ⟩ :=
    degreeSix_exists_terminal h 0 (by decide) (by decide) fun i => (secondCaps i).2.1
  obtain ⟨rfl, hJ⟩ := secondSource0Menu hRowJ
  obtain ⟨R, mR, hIndR, hLocalR, hChainR, hRowR⟩ :=
    degreeSix_exists_terminal h 5 (by decide) (by decide) fun i => (secondCaps i).2.1
  rcases secondSource5Menu hRowR with ⟨rfl, hR⟩ | ⟨rfl, hRAlt⟩
  · have hZero := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndR hLocalR hChainR hR (by decide)
    obtain ⟨K, mK, hIndK, hLocalK, hChainK, hRowK⟩ :=
      degreeSix_exists_terminal h 10 (by decide) (by decide) fun i => (secondCaps i).2.1
    obtain ⟨rfl, hK | hKAlt⟩ := secondSource10Menu hRowK
    · have hBound := degreeSix_compulsory_partner_budget h (A := secondPartners) (b := 1)
        (by decide) hIndK hLocalK hChainK hK hIndR hR hZero
        (by decide) (by decide) (by decide) (secondCommon h) (by decide) (by decide)
      have hCard : secondPartners.card = 4 := by decide
      omega
    · have hZeroK := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndK hLocalK hChainK hKAlt (by decide)
      exact secondAlt_impossible h hChainJ hJ hIndK hKAlt hZeroK
  · have hZeroR := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndR hLocalR hChainR hRAlt (by decide)
    exact secondAlt_impossible h hChainJ hJ hIndR hRAlt hZeroR

end Erdos151.Order67
