import Order67TwelveHighElevenIsolates
import Order67ElevenHighElevenEightGrades

/-! Marked and raw budgets after isolating the eight-spoke class at independence eleven. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_eight_of_isolated_eight
  bare_chain_retained_spoke_count retained_center_contact)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def isolates (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) : Finset (Fin 67) :=
  H.filter fun v => spokes G H v = 8

noncomputable def sevenDeficit (G : SimpleGraph (Fin 67)) (H I : Finset (Fin 67)) : Nat :=
  ∑ v ∈ I ∩ H, (7 - spokes G H v)

theorem isolates_subset : isolates G H ⊆ H := filter_subset _ _

open Classical in
theorem Context.isolate_no_high_edge (c : Context G H) {v w : Fin 67}
    (hv : v ∈ isolates G H) (hw : w ∈ H) : ¬ G.Adj v w := by
  intro hEdge
  exact (c.eight_spoke_neighbors_are_bare_lows (mem_filter.mp hv).1 (mem_filter.mp hv).2 hEdge).1 hw

open Classical in
theorem Context.isolate_grade (c : Context G H) {v : Fin 67} (hv : v ∈ isolates G H) :
    bareDegree G v = 8 :=
  bare_grade_eight_of_isolated_eight
    (fun _ hw hw8 _ hx h => c.isolate_no_high_edge (mem_filter.mpr ⟨hw, hw8⟩) hx h.1)
    (mem_filter.mp hv).1 (mem_filter.mp hv).2

open Classical in
theorem Context.isolated_marked_budget (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + sevenDeficit G H I + 2 * (isolates G H).card ≤
      5 * I.card + 24 + 3 * (I ∩ isolates G H).card +
        (if u ∈ isolates G H then 2 else 0) := by
  let A := isolates G H
  let S := I ∩ H
  let U := (H \ I).erase u
  have hBudget := bare_terminal_remaining_excess_cap hI (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    (fun v hv => c.spokes_at_most_eight (mem_inter.mp hv).2) (floor := effective G I) le_rfl
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u +
    bareRemainingExcess G H I u ≤ 5 * I.card + S.card + 2 * H.card at hBudget
  rw [c.twelve] at hBudget
  have hEach (v : Fin 67) (hv : v ∈ S) :
      (8 - spokes G H v) + (if spokes G H v = 8 then 1 else 0) =
        (7 - spokes G H v) + 1 := by
    have hMax := c.spokes_at_most_eight (mem_inter.mp hv).2
    split <;> omega
  have hSelected : S.filter (fun v => spokes G H v = 8) = I ∩ A := by
    ext v
    simp [S, A, isolates, and_assoc]
  have hDeficit := sum_congr rfl hEach
  simp only [sum_add_distrib, ← sum_filter, hSelected, sum_const, smul_eq_mul, mul_one] at hDeficit
  change spokeDeficit G H I + (I ∩ A).card = sevenDeficit G H I + S.card at hDeficit
  have hNone (v : Fin 67) (hv : v ∈ U ∩ A) : bareContacts G S v = 0 := by
    change (S.filter (Bare G v)).card = 0
    rw [card_eq_zero]
    exact eq_empty_iff_forall_notMem.mpr fun w hw =>
      c.isolate_no_high_edge (mem_inter.mp hv).2
        (mem_inter.mp (mem_filter.mp hw).1).2 (mem_filter.mp hw).2.1
  have hLoss := sum_le_sum (s := U ∩ A) (f := fun _ => 2)
    (g := fun v => 2 - bareContacts G S v) (fun v hv => by simp [hNone v hv])
  rw [sum_const, smul_eq_mul] at hLoss
  have hCharge := hLoss.trans
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => Nat.zero_le _))
  change (U ∩ A).card * 2 ≤ markedShortage G H I u at hCharge
  have hOmitted : U ∩ A = (A \ I).erase u := by
    ext v
    simp only [U, mem_inter, mem_erase, mem_sdiff]
    constructor
    · tauto
    · rintro ⟨hne, hvA, hvI⟩
      exact ⟨⟨hne, isolates_subset hvA, hvI⟩, hvA⟩
  rw [hOmitted] at hCharge
  have hPart := card_sdiff_add_card_inter A I
  rw [inter_comm A I] at hPart
  change effective G I + bareContacts G (I \ H) u + sevenDeficit G H I + 2 * A.card ≤
    5 * I.card + 24 + 3 * (I ∩ A).card + (if u ∈ A then 2 else 0)
  by_cases huA : u ∈ A
  · have hErase := card_erase_add_one (show u ∈ A \ I from mem_sdiff.mpr ⟨huA, (mem_sdiff.mp hu).2⟩)
    rw [if_pos huA]
    omega
  · have hNot : u ∉ A \ I := fun h => huA (mem_sdiff.mp h).1
    rw [erase_eq_of_notMem hNot] at hCharge
    rw [if_neg huA]
    omega

open Classical in
theorem Context.isolated_raw_budget (c : Context G H) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hu : u ∉ I) {d s : Nat} (hBase : 8 * d ≤ s)
    (hGrade : ∀ v ∈ I ∩ H, v ∉ isolates G H →
      d * bareDegree G v ≤ s + (7 - spokes G H v)) :
    d * (effective G I + (bareContacts G I u - 2)) + (s - 8 * d) * (I ∩ isolates G H).card ≤
      (5 * d) * I.card + (s - 5 * d) * (I ∩ H).card + sevenDeficit G H I := by
  let A := isolates G H
  let S := I ∩ H
  have hEach (v : Fin 67) (hv : v ∈ S) :
      d * bareDegree G v + (if v ∈ A then s - 8 * d else 0) ≤ s + (7 - spokes G H v) := by
    by_cases h : v ∈ A
    · rw [if_pos h, c.isolate_grade h, Nat.mul_comm d 8]
      omega
    · simpa only [if_neg h, add_zero] using hGrade v hv h
  have hSelected : S.filter (fun v => v ∈ A) = I ∩ A := by
    ext v
    simp only [S, mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, isolates_subset h.2⟩, h.2⟩⟩
  have hHigh := sum_le_sum hEach
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, hSelected, sum_const, smul_eq_mul] at hHigh
  change d * (∑ v ∈ S, bareDegree G v) + (I ∩ A).card * (s - 8 * d) ≤
    S.card * s + sevenDeficit G H I at hHigh
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSplit
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hRaw : d * (effective G I + (bareContacts G I u - 2)) ≤
      d * (∑ v ∈ I \ H, bareDegree G v) + d * (∑ v ∈ S, bareDegree G v) := by
    rw [← Nat.mul_add, hSplit]
    exact Nat.mul_le_mul_left d (centered_excess hI hu)
  have hLow' : d * (∑ v ∈ I \ H, bareDegree G v) ≤ (5 * d) * (I \ H).card := by
    exact (Nat.mul_le_mul_left d hLow).trans_eq (by ac_rfl)
  have hCap : 5 * d ≤ s := by omega
  have hHighScale : S.card * s = (5 * d) * S.card + (s - 5 * d) * S.card := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hCap, Nat.mul_comm]
  have hHigh' : d * (∑ v ∈ S, bareDegree G v) + (s - 8 * d) * (I ∩ A).card ≤
      (5 * d) * S.card + (s - 5 * d) * S.card + sevenDeficit G H I := by
    simpa only [Nat.mul_comm (I ∩ A).card, hHighScale] using hHigh
  have hScaleI : (5 * d) * I.card = (5 * d) * (I \ H).card + (5 * d) * S.card := by
    rw [← hPart, Nat.mul_add]
  change _ + (s - 8 * d) * (I ∩ A).card ≤ (5 * d) * I.card +
    (s - 5 * d) * S.card + sevenDeficit G H I
  rw [hScaleI]
  omega

open Classical in
theorem Context.isolated_bare_terminal (c : Context G H)
    {u : Fin 67} (hu : u ∈ H) (hGrade : 9 ≤ bareDegree G u) :
    ∃ (I : Finset (Fin 67)) (m : Nat), G.IsIndepSet I ∧ OrdinaryLocal G I ∧
      u ∈ H \ I ∧ I.card = bareDegree G u + m ∧
      (I ∩ H).card + spokes G H u ≤ bareDegree G u + 2 * m ∧
      (I ∩ isolates G H).card ≤ 2 * m ∧
      spokes G H u - m ≤ bareContacts G (I \ H) u ∧
      bareDegree G u - m ≤ bareContacts G I u := by
  let B := bareRow G u
  have hB : B.card = bareDegree G u := rfl
  have hInd : G.IsIndepSet B := bareNeighbors_independent G univ u
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hInd
  have hBounds := enlargement_chain_bounds hChain
  have hUpper := hI.card_le_indepNum
  rw [c.eleven] at hUpper
  have hSmall : m < bareDegree G u := by omega
  obtain ⟨huI, hKeep⟩ := bare_chain_retained_spoke_count (H := H) hI hChain hSmall
  have hOld (v : Fin 67) (hv : v ∈ B) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨_, hAll⟩ := retained_center_contact hOld hI hChain (by omega)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hSplit := (bare_row_cut (G := G) (H := H) u).1
  change (B ∩ H).card + spokes G H u = bareDegree G u at hSplit
  have hNew : I ∩ isolates G H ⊆ I \ B := by
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_inter.mp hv).1, fun hvB =>
      c.isolate_no_high_edge (mem_inter.mp hv).2 hu (hOld v hvB).1.symm⟩
  exact ⟨I, m, hI, hLocal, mem_sdiff.mpr ⟨hu, huI⟩, by omega, by omega,
    (card_le_card hNew).trans hBounds.2.2, hKeep, by omega⟩

end Erdos151.Order67.TwelveHighEleven
