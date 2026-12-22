import Order67DegreeSixArchiveArgument

/-! A direct ambient exclusion of archive case `e3bf6b627`. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The graph and spokes of the third case in the archived numbering. -/
def zeroMarkH5ThirdArchive : DegreeSixLabel where
  mask x := #[8224, 8320, 8448, 8704, 9216, 65, 32, 2050, 2052, 4104, 4112, 384, 1536, 31][x.val]?.getD 0
  spokes x := #[7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 5][x.val]?.getD 0

private def thirdT : Finset (Fin 14) := {0, 1, 2, 3, 4, 6, 11, 12}
private def thirdS : Finset (Fin 14) := {5, 7, 8, 9, 10, 13}
private def thirdS0 : Finset (Fin 14) := {6, 7, 8, 9, 10, 13}
private def thirdAlt : Finset (Fin 14) := {1, 2, 5, 9, 10, 11}
private def thirdPartners : Finset (Fin 14) := {0, 1, 2, 11}

private theorem thirdCaps : ∀ i, zeroMarkH5ThirdArchive.grade i ≤ 10 ∧
    zeroMarkH5ThirdArchive.spokes i ≤ 8 ∧
    zeroMarkH5ThirdArchive.grade i ≤ 8 + (8 - zeroMarkH5ThirdArchive.spokes i) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem thirdSource5Menu {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH5ThirdArchive 5 m S) : m = 3 ∧ S = thirdT :=
  degreeSixMenuCheck_sound (accept := fun m S => m = 3 ∧ S = thirdT) (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem thirdSource12Menu {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate zeroMarkH5ThirdArchive 12 m S) :
    m = 2 ∧ (S = thirdS ∨ S = thirdS0 ∨ S = thirdAlt) :=
  degreeSixMenuCheck_sound (accept := fun m S => m = 2 ∧ (S = thirdS ∨ S = thirdS0 ∨ S = thirdAlt))
    (by decide +kernel) h

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

private theorem thirdCommon (h : DegreeSixAmbient G e zeroMarkH5ThirdArchive)
    (i : Fin 14) (hi : i ∈ thirdPartners) :
    ∃ l ∉ univ.map e, Bare G (e 12) l ∧ Bare G (e i) l := by
  have hData : ∀ j ∈ thirdPartners, zeroMarkH5ThirdArchive.grade j = 9 ∧
      (zeroMarkH5ThirdArchive.neighbors j).card ≤ 2 ∧
      j ∉ zeroMarkH5ThirdArchive.neighbors 12 ∧
      Disjoint (zeroMarkH5ThirdArchive.neighbors j) (zeroMarkH5ThirdArchive.neighbors 12) := by
    decide +kernel
  obtain ⟨hNine, hWidth, hMiss, hDisjoint⟩ := hData i hi
  exact h.compulsory_seven_spoke_common_low thirdCaps 12 i (by decide) (by decide) hNine hWidth hMiss hDisjoint

/-- Source 5 reserves distinct compulsory shared lows. Both surviving
XI supports at source 12 have too few discard slots and retained contacts. -/
theorem zero_mark_h5_third_archive_excluded (h : DegreeSixAmbient G e zeroMarkH5ThirdArchive) : False := by
  obtain ⟨R, mR, hIndR, hLocalR, hChainR, hRowR⟩ :=
    degreeSix_exists_terminal h 5 (by decide) (by decide) fun i => (thirdCaps i).2.1
  obtain ⟨rfl, hR⟩ := thirdSource5Menu hRowR
  have hZero := degreeSix_zero_excess_of_slack_zero h (by decide) (by decide) hIndR hLocalR hChainR hR (by decide)
  obtain ⟨K, m, hInd, hLocal, hChain, hRow⟩ :=
    degreeSix_exists_terminal h 12 (by decide) (by decide) fun i => (thirdCaps i).2.1
  obtain ⟨rfl, hSupport⟩ := thirdSource12Menu hRow
  rcases hSupport with hS | hS0 | hAlt
  · have hBound := degreeSix_compulsory_partner_budget h (A := thirdPartners) (b := 1)
      (by decide) hInd hLocal hChain hS hIndR hR hZero
      (by decide) (by decide) (by decide) (thirdCommon h) (by decide) (by decide)
    have hCard : thirdPartners.card = 4 := by decide
    omega
  · have hBound := degreeSix_compulsory_partner_budget h (A := {1, 2, 11}) (b := 0)
      (by decide) hInd hLocal hChain hS0 hIndR hR hZero (by decide) (by decide) (by decide)
      (fun i hi => thirdCommon h i ((by decide : ({1, 2, 11} : Finset (Fin 14)) ⊆ thirdPartners) hi))
      (by decide) (by decide)
    have hCard : ({1, 2, 11} : Finset (Fin 14)).card = 3 := by decide
    omega
  · exact degreeSix_zero_receiver_blocks_saturated_terminal h thirdCaps (y := 5)
      hIndR hChain hAlt hR (by decide) (by decide) (by decide) (by decide) hZero

end Erdos151.Order67
