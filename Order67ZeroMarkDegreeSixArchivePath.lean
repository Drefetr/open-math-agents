import Order67DegreeSixArchiveArgument

/-! Two archived degree-six labels with the same bare high graph. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The archived cases `1c40d069` and `b9c6281b` differ at label twelve. -/
def zeroMarkH6ArchivePathLabel (spokes12 : Nat) : DegreeSixLabel where
  mask x := #[8256, 8256, 8320, 8320, 8448, 8704, 3, 12, 1040, 2080, 4352, 4608, 3072, 63][x.val]?.getD 0
  spokes x := if x = 13 then 4 else if x = 12 then spokes12 else 7

private def pathS : Finset (Fin 14) := {6, 7, 8, 9, 12, 13}
private def pathT : Finset (Fin 14) := {0, 1, 2, 3, 4, 5, 10, 11}
private def pathAlt0 : Finset (Fin 14) := {0, 1, 7, 8, 9, 12}
private def pathAlt2 : Finset (Fin 14) := {2, 3, 6, 8, 9, 12}
private def pathPartners : Finset (Fin 14) := {0, 1, 2, 3, 5}

private theorem pathCaps (w : Nat) (hw : w = 6 ∨ w = 7) :
    ∀ i, (zeroMarkH6ArchivePathLabel w).grade i ≤ 10 ∧
      (zeroMarkH6ArchivePathLabel w).spokes i ≤ 8 ∧
      (zeroMarkH6ArchivePathLabel w).grade i ≤ 8 + (8 - (zeroMarkH6ArchivePathLabel w).spokes i) := by
  rcases hw with rfl | rfl <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem pathLowSource6 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate (zeroMarkH6ArchivePathLabel 6) 6 m S) : m = 3 ∧ S = pathT :=
  degreeSixMenuCheck_sound (accept := fun m S => m = 3 ∧ S = pathT) (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem pathLowSource10 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate (zeroMarkH6ArchivePathLabel 6) 10 m S) : m = 2 ∧ S = pathS :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem pathHighSource0 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate (zeroMarkH6ArchivePathLabel 7) 0 m S) : m = 2 ∧ S = pathS :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem pathHighSource2 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate (zeroMarkH6ArchivePathLabel 7) 2 m S) : m = 2 ∧ S = pathS :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem pathHighSource6 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate (zeroMarkH6ArchivePathLabel 7) 6 m S) :
    (m = 3 ∧ S = pathT) ∨ (m = 2 ∧ S = pathAlt0) :=
  degreeSixMenuCheck_sound (accept := fun m S => (m = 3 ∧ S = pathT) ∨ (m = 2 ∧ S = pathAlt0))
    (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem pathHighSource10 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate (zeroMarkH6ArchivePathLabel 7) 10 m S) :
    m = 2 ∧ (S = pathS ∨ S = pathAlt0 ∨ S = pathAlt2) :=
  degreeSixMenuCheck_sound (accept := fun m S => m = 2 ∧ (S = pathS ∨ S = pathAlt0 ∨ S = pathAlt2))
    (by decide +kernel) h

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem pathBudgetsImpossible {w : Nat} (hw : w = 6 ∨ w = 7)
    (h : DegreeSixAmbient G e (zeroMarkH6ArchivePathLabel w)) {K R : Finset (Fin n)}
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K)
    (hChain : OrdinaryEnlargementChain G (bareNeighborhood G (e 10)) K 2)
    (hS : highLabels e K = pathS) (hIndR : G.IsIndepSet R) (hT : highLabels e R = pathT)
    (hZero : (∑ l ∈ (univ \ univ.map e) \ R, (bareContacts G R l - 2)) = 0) : False := by
  have hData : ∀ j ∈ pathPartners, (zeroMarkH6ArchivePathLabel w).grade j = 9 ∧
      ((zeroMarkH6ArchivePathLabel w).neighbors j).card ≤ 2 ∧
      j ∉ (zeroMarkH6ArchivePathLabel w).neighbors 10 ∧
      Disjoint ((zeroMarkH6ArchivePathLabel w).neighbors j) ((zeroMarkH6ArchivePathLabel w).neighbors 10) := by
    rcases hw with rfl | rfl <;> decide +kernel
  have hNine : (zeroMarkH6ArchivePathLabel w).grade 10 = 9 := by rcases hw with rfl | rfl <;> decide
  have hSat : ∀ i ∈ pathPartners, i ∉ pathS ∧ 2 ≤ (zeroMarkH6ArchivePathLabel w).crossings i pathS := by
    rcases hw with rfl | rfl <;> decide +kernel
  have hCover (i : Fin 14) (hi : i ∈ pathPartners) : ∃ l ∉ univ.map e, Bare G (e 10) l ∧ Bare G (e i) l := by
    obtain ⟨hGrade, hWidth, hNot, hDisjoint⟩ := hData i hi
    have hCenterWidth : ((zeroMarkH6ArchivePathLabel w).neighbors 10).card ≤ 2 := by
      change ((zeroMarkH6ArchivePathLabel 6).neighbors 10).card ≤ 2
      decide
    exact h.compulsory_seven_spoke_common_low (pathCaps w hw) 10 i hNine hCenterWidth
      hGrade hWidth hNot hDisjoint
  have hSlack : degreeSixSlack (zeroMarkH6ArchivePathLabel w) 10 2 pathS = w - 6 := by
    rcases hw with rfl | rfl <;> decide
  have hBound := degreeSix_compulsory_partner_budget h (A := pathPartners) hNine
    hInd hLocal hChain hS hIndR hT hZero (by decide) (by decide) (by decide) hCover hSat hSlack
  have hCard : pathPartners.card = 5 := by decide
  omega

/-- The five compulsory partners of source ten exceed its two discard slots. -/
theorem zero_mark_h6_archive_path_six_excluded (h : DegreeSixAmbient G e (zeroMarkH6ArchivePathLabel 6)) : False := by
  have hCaps := pathCaps 6 (Or.inl rfl)
  obtain ⟨R, mR, hIndR, hLocalR, hChainR, hRowR⟩ :=
    degreeSix_exists_terminal h 6 (by decide) (by decide) fun i => (hCaps i).2.1
  obtain ⟨rfl, hT⟩ := pathLowSource6 hRowR
  have hZero := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndR hLocalR hChainR hT (by decide)
  obtain ⟨K, mK, hInd, hLocal, hChain, hRowK⟩ :=
    degreeSix_exists_terminal h 10 (by decide) (by decide) fun i => (hCaps i).2.1
  obtain ⟨rfl, hS⟩ := pathLowSource10 hRowK
  exact pathBudgetsImpossible (Or.inl rfl) h hInd hLocal hChain hS hIndR hT hZero

/-- The saturated terminals at sources zero and two remove the alternative
supports. The five compulsory partners then exceed the remaining budget. -/
theorem zero_mark_h6_archive_path_seven_excluded (h : DegreeSixAmbient G e (zeroMarkH6ArchivePathLabel 7)) : False := by
  have hCaps := pathCaps 7 (Or.inr rfl)
  have hSpokes (i : Fin 14) := (hCaps i).2.1
  obtain ⟨J, mJ, _, _, hChainJ, hRowJ⟩ := degreeSix_exists_terminal h 0 (by decide) (by decide) hSpokes
  obtain ⟨rfl, hJ⟩ := pathHighSource0 hRowJ
  have hAlt0 (R : Finset (Fin n)) (x : Fin 14) (hx : (zeroMarkH6ArchivePathLabel 7).grade x = 9)
      (hIndR : G.IsIndepSet R) (hLocalR : OrdinaryLocal G R)
      (hChainR : OrdinaryEnlargementChain G (bareNeighborhood G (e x)) R 2)
      (hR : highLabels e R = pathAlt0) (hSlack : degreeSixSlack (zeroMarkH6ArchivePathLabel 7) x 2 pathAlt0 = 0) : False := by
    have hZero := degreeSix_zero_excess_of_slack_zero h hx (by decide) hIndR hLocalR hChainR hR hSlack
    exact degreeSix_zero_receiver_blocks_saturated_terminal h hCaps (y := 0) hIndR hChainJ hJ hR
      (by decide) (by decide) (by decide) (by decide) hZero
  obtain ⟨R, mR, hIndR, hLocalR, hChainR, hRowR⟩ := degreeSix_exists_terminal h 6 (by decide) (by decide) hSpokes
  rcases pathHighSource6 hRowR with ⟨rfl, hT⟩ | ⟨rfl, hRAlt⟩
  · have hZero := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndR hLocalR hChainR hT (by decide)
    obtain ⟨K, mK, hInd, hLocal, hChain, hRowK⟩ := degreeSix_exists_terminal h 10 (by decide) (by decide) hSpokes
    obtain ⟨rfl, hS | hKAlt0 | hKAlt2⟩ := pathHighSource10 hRowK
    · exact pathBudgetsImpossible (Or.inr rfl) h hInd hLocal hChain hS hIndR hT hZero
    · exact hAlt0 K 10 (by decide) hInd hLocal hChain hKAlt0 (by decide)
    · obtain ⟨J2, mJ2, _, _, hChainJ2, hRowJ2⟩ := degreeSix_exists_terminal h 2 (by decide) (by decide) hSpokes
      obtain ⟨rfl, hJ2⟩ := pathHighSource2 hRowJ2
      have hZeroK := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hInd hLocal hChain hKAlt2 (by decide)
      exact degreeSix_zero_receiver_blocks_saturated_terminal h hCaps (y := 2) hInd hChainJ2 hJ2 hKAlt2
        (by decide) (by decide) (by decide) (by decide) hZeroK
  · exact hAlt0 R 6 (by decide) hIndR hLocalR hChainR hRAlt (by decide)

end Erdos151.Order67
