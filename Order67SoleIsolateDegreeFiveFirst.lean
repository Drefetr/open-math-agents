import Order67SoleIsolateDegreeSixAmbient

/-! The first sole-isolate degree-five joint label and its two exact XI rows. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The first surviving degree-five high graph and its low spoke counts. -/
def degreeFiveFirst : DegreeSixLabel where
  mask x := #[4192, 4192, 4480, 4480, 5632, 3, 3, 12, 12, 2064, 2064, 1536, 31, 0][x.val]?.getD 0
  spokes x := #[6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 5, 8][x.val]?.getD 0

private def support7 : Finset (Fin 14) := {2, 3, 5, 6, 9, 10}
private def support9 : Finset (Fin 14) := {4, 5, 6, 7, 8, 11}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem degreeFiveFirst_row7 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate degreeFiveFirst 7 m S) : m = 2 ∧ S = support7 :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private theorem degreeFiveFirst_row9 {m : Nat} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate degreeFiveFirst 9 m S) : m = 2 ∧ S = support9 :=
  rowCheck_sound (by decide +kernel) h

/-- At the first sole-isolate degree-five label, the shared low of 7 and 0
forces the pair 5,6 at the other discarded low. The exact XI at 9
cannot absorb the resulting low excess. -/
theorem sole_isolate_degree_five_first_excluded (e : Fin 14 ↪ Fin n)
    (hBare : ∀ i j, j ∈ degreeFiveFirst.neighbors i ↔ Bare G (e i) (e j))
    (hSpokes : ∀ i, bareContacts G (univ \ univ.map e) (e i) = degreeFiveFirst.spokes i)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloors : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) : False := by
  classical
  have h : DegreeSixAmbient G e degreeFiveFirst := ⟨hBare, hSpokes, hLow, hMax, hFloors⟩
  have hCaps : ∀ i, degreeFiveFirst.grade i ≤ 10 ∧ degreeFiveFirst.spokes i ≤ 8 ∧
      degreeFiveFirst.grade i ≤ 8 + (8 - degreeFiveFirst.spokes i) := by decide
  obtain ⟨K, mK, hK, hLocalK, hChainK, hRowK⟩ :=
    degreeSix_exists_terminal h 7 (by decide) (by decide) (fun i => (hCaps i).2.1)
  obtain ⟨R, mR, hR, hLocalR, hChainR, hRowR⟩ :=
    degreeSix_exists_terminal h 9 (by decide) (by decide) (fun i => (hCaps i).2.1)
  obtain ⟨rfl, hLabelsK⟩ := degreeFiveFirst_row7 hRowK
  obtain ⟨rfl, hLabelsR⟩ := degreeFiveFirst_row9 hRowR
  obtain ⟨hxOut, hCap, _⟩ := degreeSix_exact_terminal h (x := 7) (by decide) hK hLocalK hChainK
    (by rw [hLabelsK]; decide) (by rw [hLabelsK]; decide)
  obtain ⟨_, _, hZeroR⟩ := degreeSix_exact_terminal h (x := 9) (by decide) hR hLocalR hChainR
    (by rw [hLabelsR]; decide) (by rw [hLabelsR]; decide)
  have hInK (i : Fin 14) (hi : i ∈ support7) : e i ∈ K :=
    (mem_highLabels e K i).mp (hLabelsK.symm ▸ hi)
  have hInR (i : Fin 14) (hi : i ∈ support9) : e i ∈ R :=
    (mem_highLabels e R i).mp (hLabelsR.symm ▸ hi)
  have hNotInK : e 0 ∉ K := by
    intro hmem
    have hi := (mem_highLabels e K 0).mpr hmem
    rw [hLabelsK] at hi
    exact (by decide : (0 : Fin 14) ∉ support7) hi
  have hGain : (K ∩ univ.map e).card = (bareNeighborhood G (e 7) ∩ univ.map e).card + 4 := by
    rw [← highLabels_map, h.oldHigh, card_map, hLabelsK]
    decide
  have hMiss (z : Fin n) (hz : z ∈ bareNeighborhood G (e 7) ∩ univ.map e) :
      ¬ G.Adj (e 0) z := by
    obtain ⟨hzI, hzHigh⟩ := mem_inter.mp hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hzHigh
    have hCommon := (by decide : ∀ j ∈ degreeFiveFirst.neighbors 7, j ∈ degreeFiveFirst.neighbors 12)
      i ((h.old 7 i).mp hzI)
    exact ordinary_nonadjacent_of_common_bare_neighbor
      ((hBare 12 0).mp (by decide)) ((hBare 12 i).mp hCommon)
  have hNew (i : Fin 14) (hi : i ∈ support7) (hNotOld : i ∉ degreeFiveFirst.neighbors 7) :
      e i ∈ K \ bareNeighborhood G (e 7) :=
    mem_sdiff.mpr ⟨hInK i hi, fun hz => hNotOld ((h.old 7 i).mp hz)⟩
  have hExcess := ordinary_terminal_forced_discard_pair_low_excess_of_no_append
    hChainK hGain (fun z hz => (mem_filter.mp hz).2)
    (h.noAppendR hCaps 7 0 (by decide) (by decide) (by decide))
    (h.nineLowGood hCaps 0 (by decide) (by decide)) hMiss
    (hNew 5 (by decide) (by decide)) (hNew 6 (by decide) (by decide))
    (e.injective.ne (by decide)) ((hBare 0 5).mp (by decide)) ((hBare 0 6).mp (by decide))
    (hCap (e 0) hNotInK (e.injective.ne (by decide)))
    (h.nineLowGood hCaps 5 (by decide) (by decide)) (h.nineLowGood hCaps 6 (by decide) (by decide))
    hxOut hR (hInR 7 (by decide)) (hInR 5 (by decide)) (hInR 6 (by decide))
  omega

end Erdos151.Order67
