import Order67SoleIsolateDegreeSixAmbient
import Order67SequentialCNF

/-! The first sole-isolate degree-five joint label and its two exact XI rows. -/

namespace Erdos151.Order67

open Finset SimpleGraph Std.Sat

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

/-- Variable one records whether a physical low has all three of 7, 5 and 6
as bare neighbors. The two units come from the source and receiver XIs. -/
def degreeFiveFirstCNF : CNF Nat := ⟨#[[(1, true)], [(1, false)]]⟩

theorem degreeFiveFirstCNF_unsat (assignment : Nat → Bool) :
    ¬ degreeFiveFirstCNF.Sat assignment := by
  cases h : assignment 1 <;>
    simp [degreeFiveFirstCNF, CNF.Sat, CNF.eval, CNF.Clause.eval, h]

/-- Any ambient realization of the first degree-five label would satisfy
both clauses under its actual low-mask presence assignment. -/
theorem sole_isolate_degree_five_first_formula_sat (e : Fin 14 ↪ Fin n)
    (h : DegreeSixAmbient G e degreeFiveFirst) :
    ∃ assignment : Nat → Bool, degreeFiveFirstCNF.Sat assignment := by
  classical
  have hCaps : ∀ i, degreeFiveFirst.grade i ≤ 10 ∧ degreeFiveFirst.spokes i ≤ 8 ∧
      degreeFiveFirst.grade i ≤ 8 + (8 - degreeFiveFirst.spokes i) := by decide
  obtain ⟨K, mK, hK, hLocalK, hChainK, hRowK⟩ :=
    degreeSix_exists_terminal h 7 (by decide) (by decide) (fun i => (hCaps i).2.1)
  obtain ⟨R, mR, hR, hLocalR, hChainR, hRowR⟩ :=
    degreeSix_exists_terminal h 9 (by decide) (by decide) (fun i => (hCaps i).2.1)
  obtain ⟨rfl, hLabelsK⟩ := degreeFiveFirst_row7 hRowK
  obtain ⟨rfl, hLabelsR⟩ := degreeFiveFirst_row9 hRowR
  obtain ⟨_, hCap, _⟩ := degreeSix_exact_terminal h (x := 7) (by decide) hK hLocalK hChainK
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
      ((h.bare 12 0).mp (by decide)) ((h.bare 12 i).mp hCommon)
  have hNew (i : Fin 14) (hi : i ∈ support7) (hNotOld : i ∉ degreeFiveFirst.neighbors 7) :
      e i ∈ K \ bareNeighborhood G (e 7) :=
    mem_sdiff.mpr ⟨hInK i hi, fun hz => hNotOld ((h.old 7 i).mp hz)⟩
  let present : Prop := ∃ b ∉ univ.map e, Bare G (e 7) b ∧ Bare G (e 5) b ∧ Bare G (e 6) b
  have hPresent : present := by
    have hIInd : G.IsIndepSet (bareNeighborhood G (e 7) : Finset (Fin n)) := by
      intro a ha b hb _ hab
      have haEdge : Bare G (e 7) a := (mem_filter.mp ha).2
      have hbEdge : Bare G (e 7) b := (mem_filter.mp hb).2
      exact haEdge.2 ⟨b, hbEdge.1.symm, hab.symm⟩
    obtain ⟨a, ha, _, hya⟩ := bare_shared_old_low_of_no_append_and_high_misses
      hIInd (h.noAppendR hCaps 7 0 (by decide) (by decide) (by decide))
      (h.nineLowGood hCaps 0 (by decide) (by decide)) hMiss
    obtain ⟨b, _, hbLow, hxb, hub, hvb⟩ := ordinary_terminal_forced_discard_pair
      hChainK hGain (fun z hz => (mem_filter.mp hz).2) ha hya
      (hNew 5 (by decide) (by decide)) (hNew 6 (by decide) (by decide))
      (e.injective.ne (by decide)) ((h.bare 0 5).mp (by decide)) ((h.bare 0 6).mp (by decide))
      (hCap (e 0) hNotInK (e.injective.ne (by decide)))
      (h.nineLowGood hCaps 5 (by decide) (by decide)) (h.nineLowGood hCaps 6 (by decide) (by decide))
    exact ⟨b, hbLow, hxb, hub, hvb⟩
  have hForbidden : ¬ present := by
    rintro ⟨b, hbLow, hb7, hb5, hb6⟩
    have h7R : e 7 ∈ R := hInR 7 (by decide)
    have h5R : e 5 ∈ R := hInR 5 (by decide)
    have h6R : e 6 ∈ R := hInR 6 (by decide)
    have hbOut : b ∉ R := by
      intro hbR
      exact hR h7R hbR hb7.1.ne hb7.1
    have flip {u : Fin n} (edge : Bare G u b) : Bare G b u :=
      ⟨edge.1.symm, fun ⟨z, hzb, hzu⟩ => edge.2 ⟨z, hzu, hzb⟩⟩
    have hThree : ({e 7, e 5, e 6} : Finset (Fin n)) ⊆ R.filter (Bare G b) := by
      simp [insert_subset_iff, h7R, h5R, h6R, flip hb7, flip hb5, flip hb6]
    have hCard : 3 ≤ bareContacts G R b := by
      have h75 : e 7 ≠ e 5 := e.injective.ne (by decide)
      have h76 : e 7 ≠ e 6 := e.injective.ne (by decide)
      have h56 : e 5 ≠ e 6 := e.injective.ne (by decide)
      simpa [bareContacts, h75, h76, h56] using card_le_card hThree
    have hb : b ∈ (univ \ univ.map e) \ R := by simp [hbLow, hbOut]
    have hOne := single_le_sum (f := fun z => bareContacts G R z - 2)
      (fun _ _ => Nat.zero_le _) hb
    omega
  refine ⟨fun _ => decide present, ?_⟩
  have ht : decide present = true := decide_eq_true hPresent
  have hf : decide present = false := decide_eq_false hForbidden
  unfold CNF.Sat CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  intro clause hClause
  simp [degreeFiveFirstCNF] at hClause
  rcases hClause with rfl | rfl
  · simp [CNF.Clause.eval, ht]
  · simp [CNF.Clause.eval, hf]

/-- The full graph-to-formula-to-contradiction exclusion for this labeled graph. -/
theorem sole_isolate_degree_five_first_excluded (e : Fin 14 ↪ Fin n)
    (hBare : ∀ i j, j ∈ degreeFiveFirst.neighbors i ↔ Bare G (e i) (e j))
    (hSpokes : ∀ i, bareContacts G (univ \ univ.map e) (e i) = degreeFiveFirst.spokes i)
    (hLow : ∀ z ∉ univ.map e, bareDegree G z ≤ 5)
    (hMax : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12)
    (hFloors : ∀ K : Finset (Fin n), OrdinaryLocal G K →
      let pack := ∑ z ∈ univ \ K, min (bareContacts G K z) 2
      (K.card = 9 → 52 ≤ pack) ∧ (K.card = 10 → 63 ≤ pack) ∧
        (K.card = 11 → 74 ≤ pack) ∧ (K.card = 12 → 84 ≤ pack)) : False := by
  obtain ⟨assignment, hSat⟩ := sole_isolate_degree_five_first_formula_sat e
    ⟨hBare, hSpokes, hLow, hMax, fun K _ hLocal => hFloors K hLocal⟩
  exact degreeFiveFirstCNF_unsat assignment hSat

end Erdos151.Order67
